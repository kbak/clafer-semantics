import Base
import ./DescriptorFold.bend as Fold
import ./ArityFixture.bend as Fixture
import ./ArityPacket.bend as Packet
import ./ArityContext.bend as Context
import ./Descriptor.bend as Descriptor
import ./DescriptorIndex.bend as Index
import ../vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/family/Family.bend as Family

def missing_index() -> Descriptor.Code<String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.packet(Bool)>:
  Descriptor.Code{Fn.Code{f => Some{Fixture.candidate(Bool)}},f => c => i => None{}}

def duplicate_index() -> Descriptor.Code<String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.packet(Bool)>:
  Descriptor.Code{Fn.Code{f => Some{Fixture.candidate(Bool)}},f => c => i => Some{False{}}}

def reject_none(+c: Formula.Code<Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit>, -l: Packet.args_Fiber(String,Fixture.packet(Bool),Vertex.Box{Unit{}}),
    result: &e: Bool -> (Descriptor.IndexAt(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.packet(Bool),missing_index(),Vertex.Box{Unit{}},c,l,e) &
      Descriptor.ArgumentValue(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.context(),Fixture.packet(Bool),Vertex.Box{Unit{}},c,l,e))) -> Empty:
  match result:
    case (e,(index,value)):
      Logic.false_true(Equal.cong(Maybe<&2,Bool>,Bool,Descriptor.is_some(Bool),None{},Some{e},index))

# [proof->req~formalcd-metamodel-examples~1]
def missing_index_rejected(valid: Descriptor.ValidAt<String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.arity(Bool),Fixture.graph(Unit),Fixture.context(),Fixture.packet(Bool),missing_index(),Vertex.Box{Unit{}}>) -> Empty:
  Fold.use(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.arity(Bool),Fixture.graph(Unit),Fixture.context(),Fixture.packet(Bool),missing_index(),Vertex.Box{Unit{}},Empty,valid,
    candidate => selected => admitted => forward => backward => injective => pred_nonempty => pred_values => reject_none(candidate,Fixture.args_fiber(Bool,Vertex.Box{Unit{}},False{}),forward(Fixture.args_fiber(Bool,Vertex.Box{Unit{}},False{}))))

def reject_duplicate(+c: Formula.Code<Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit>, result: &l: Packet.args_Fiber(String,Fixture.packet(Bool),Vertex.Box{Unit{}}) -> Descriptor.IndexAt(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.packet(Bool),duplicate_index(),Vertex.Box{Unit{}},c,l,True{})) -> Empty:
  match result:
    case (l,index): Logic.false_true(Index.some_injective(Bool,False{},True{},index))

# [proof->req~formalcd-metamodel-examples~1]
def duplicate_index_rejected(valid: Descriptor.ValidAt<String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.arity(Bool),Fixture.graph(Unit),Fixture.context(),Fixture.packet(Bool),duplicate_index(),Vertex.Box{Unit{}}>) -> Empty:
  Fold.use(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.arity(Bool),Fixture.graph(Unit),Fixture.context(),Fixture.packet(Bool),duplicate_index(),Vertex.Box{Unit{}},Empty,valid,
    candidate => selected => admitted => forward => backward => injective => pred_nonempty => pred_values => reject_duplicate(candidate,backward(True{})))

def wrong_argument_context() -> Context.Code<String,Unit,Unit,Unit>:
  Context.Code{Fn.Code{x => "Symbol"},Fn.Code{x => "Class"},Fn.Code{x => "Wrong"}}

def wrong_pred_context() -> Context.Code<String,Unit,Unit,Unit>:
  Context.Code{Fn.Code{x => "Wrong"},Fn.Code{x => "Class"},Fn.Code{x => "Map"}}

def wrong(eq: {"Map" == "Wrong" : String}) -> Empty:
  Logic.false_true(Equal.cong(String,Bool,x => String.eq(x,"Wrong"),"Map","Wrong",eq))

def wrong_pred(eq: {"Symbol" == "Wrong" : String}) -> Empty:
  Logic.false_true(Equal.cong(String,Bool,x => String.eq(x,"Wrong"),"Symbol","Wrong",eq))

def reject_value(+c: Formula.Code<Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit>, -l: Packet.args_Fiber(String,Fixture.packet(Bool),Vertex.Box{Unit{}}), result: &e: Bool ->
    (Descriptor.IndexAt(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.packet(Bool),Fixture.descriptor(Bool),Vertex.Box{Unit{}},c,l,e) & Descriptor.ArgumentValue(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,wrong_argument_context(),Fixture.packet(Bool),Vertex.Box{Unit{}},c,l,e))) -> Empty:
  match c:
    case Formula.Formula{p,Graph.Code{v,Fn.Code{edges}}}:
      match result:
        case (e,(index,value)): wrong(value)

# [proof->req~formalcd-metamodel-examples~1]
def wrong_argument_rejected(valid: Descriptor.ValidAt<String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.arity(Bool),Fixture.graph(Unit),wrong_argument_context(),Fixture.packet(Bool),Fixture.descriptor(Bool),Vertex.Box{Unit{}}>) -> Empty:
  Fold.use(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.arity(Bool),Fixture.graph(Unit),wrong_argument_context(),Fixture.packet(Bool),Fixture.descriptor(Bool),Vertex.Box{Unit{}},Empty,valid,
    candidate => selected => admitted => forward => backward => injective => pred_nonempty => pred_values => reject_value(candidate,Fixture.args_fiber(Bool,Vertex.Box{Unit{}},False{}),forward(Fixture.args_fiber(Bool,Vertex.Box{Unit{}},False{}))))

def reject_pred(+c: Formula.Code<Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit>, +l: Packet.pred_Fiber(String,Fixture.packet(Bool),Vertex.Box{Unit{}}), value: Descriptor.PredValue(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,wrong_pred_context(),Fixture.packet(Bool),Vertex.Box{Unit{}},c,l)) -> Empty:
  wrong_pred(value)

# [proof->req~formalcd-metamodel-examples~1]
def wrong_pred_rejected(valid: Descriptor.ValidAt<String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.arity(Bool),Fixture.graph(Unit),wrong_pred_context(),Fixture.packet(Bool),Fixture.descriptor(Bool),Vertex.Box{Unit{}}>) -> Empty:
  Fold.use(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.arity(Bool),Fixture.graph(Unit),wrong_pred_context(),Fixture.packet(Bool),Fixture.descriptor(Bool),Vertex.Box{Unit{}},Empty,valid,
    candidate => selected => admitted => forward => backward => injective => pred_nonempty => pred_values => reject_pred(candidate,pred_nonempty,pred_values(pred_nonempty)))

# [proof->req~formalcd-metamodel-examples~1]
def missing_candidate_rejected(valid: Descriptor.ValidAt<String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.arity(Bool),Fixture.graph(Unit),Fixture.context(),Fixture.packet(Bool),Descriptor.missing(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.packet(Bool)),Vertex.Box{Unit{}}>) -> Empty:
  Descriptor.missing_rejected(String,Unit,Fixture.vertices,Fixture.edges(Bool),Unit,Unit,Fixture.arity(Bool),Fixture.graph(Unit),Fixture.context(),Fixture.packet(Bool),Vertex.Box{Unit{}},valid)

def wrong_argument_context_valid() -> Context.Valid(String,Unit,Unit,Unit,wrong_argument_context()):
  ((x => ("Symbol",{==}),x => y => eq => Fixture.unit_equal(x,y)),
    ((x => ("Class",{==}),x => y => eq => Fixture.unit_equal(x,y)),(x => ("Wrong",{==}),x => y => eq => Fixture.unit_equal(x,y))))

def wrong_pred_context_valid() -> Context.Valid(String,Unit,Unit,Unit,wrong_pred_context()):
  ((x => ("Wrong",{==}),x => y => eq => Fixture.unit_equal(x,y)),
    ((x => ("Class",{==}),x => y => eq => Fixture.unit_equal(x,y)),(x => ("Map",{==}),x => y => eq => Fixture.unit_equal(x,y))))
