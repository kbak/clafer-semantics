import Base
import ./ArityFixture.bend as Fixture
import ./ArityPacket.bend as Packet
import ./ArityContext.bend as Context
import ./Descriptor.bend as Descriptor
import ./DescriptorFold.bend as Fold
import ./DescriptorIndex.bend as Index
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/ambient/Vertex.bend as Vertex

def vertices(p: Unit) -> Data:
  Bool

def edges(p: Unit) -> Data:
  Unit

def arity(p: Unit) -> Graph.Shape<Bool,Unit>:
  Graph.Shape{Fn.Code{x => False{}},Fn.Code{x => True{}}}

def target() -> Graph.Shape<Bool,Unit>:
  Graph.Shape{Fn.Code{x => False{}},Fn.Code{x => False{}}}

def candidate() -> Formula.Code<Unit,vertices,edges,Bool,Unit>:
  Formula.Formula{Unit{},Graph.Code{Fn.identity(Bool),Fn.identity(Unit)}}

def descriptor() -> Descriptor.Code<String,Unit,vertices,edges,Bool,Unit,Fixture.packet(Unit)>:
  Descriptor.Code{Fn.Code{f => Some{candidate()}},f => c => i => Some{Unit{}}}

def vertex_name(b: Bool) -> String:
  match b:
    case False{}: "Class"
    case True{}: "OtherClass"

def context() -> Context.Code<String,Unit,Bool,Unit>:
  Context.Code{Fn.Code{x => "Symbol"},Fn.Code{vertex_name},Fn.Code{x => "Map"}}

def vertex_injective(+x: Bool, +y: Bool, h: {vertex_name(x) == vertex_name(y) : String}) -> {x == y : Bool}:
  match x y:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}:
      Logic.absurd({False{} == True{} : Bool},Logic.false_true(Equal.cong(String,Bool,x => String.eq(x,"OtherClass"),"Class","OtherClass",h)))
    case True{} False{}:
      Logic.absurd({True{} == False{} : Bool},Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(String,Bool,x => String.eq(x,"OtherClass"),"OtherClass","Class",h))))

def context_valid() -> Context.Valid(String,Unit,Bool,Unit,context()):
  ((x => ("Symbol",{==}),x => y => eq => Fixture.unit_equal(x,y)),
    ((x => (vertex_name(x),{==}),vertex_injective),(x => ("Map",{==}),x => y => eq => Fixture.unit_equal(x,y))))

def edge_rejected(result: Graph.EdgeAt(Bool,Unit,Bool,Unit,arity(Unit{}),target(),Graph.Code{Fn.identity(Bool),Fn.identity(Unit)},Unit{})) -> Empty:
  match result:
    case (edge,(value,(source,target))): Logic.false_true(target)

# [proof->req~formalcd-metamodel-examples~1]
def candidate_rejected(valid: Formula.Valid(Unit,vertices,edges,arity,Bool,Unit,target(),candidate())) -> Empty:
  match valid:
    case (vertices,edges): edge_rejected(edges(Unit{}))

def selected_rejected(+c: Formula.Code<Unit,vertices,edges,Bool,Unit>,
    selected: {Some{candidate()} == Some{c} : Maybe<&2,Formula.Code<Unit,vertices,edges,Bool,Unit>>},
    valid: Formula.Valid(Unit,vertices,edges,arity,Bool,Unit,target(),c)) -> Empty:
  candidate_rejected(Fold.equal_valid(Unit,vertices,edges,arity,Bool,Unit,target(),c,candidate(),
    Equal.sym(Formula.Code<Unit,vertices,edges,Bool,Unit>,candidate(),c,Index.some_injective(Formula.Code<Unit,vertices,edges,Bool,Unit>,candidate(),c,selected)),valid))

# The malformed target endpoint is rejected independently of optional indexing.
# [proof->req~formalcd-metamodel-examples~1]
def rejected(valid: Descriptor.ValidAt<String,Unit,vertices,edges,Bool,Unit,arity,target(),context(),Fixture.packet(Unit),descriptor(),Vertex.Box{Unit{}}>) -> Empty:
  Fold.use(String,Unit,vertices,edges,Bool,Unit,arity,target(),context(),Fixture.packet(Unit),descriptor(),Vertex.Box{Unit{}},Empty,valid,
    candidate => selected => admitted => forward => backward => injective => pred => values => selected_rejected(candidate,selected,admitted))
