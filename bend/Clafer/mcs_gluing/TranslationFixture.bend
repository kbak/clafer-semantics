import Base
import ./SourceFixture.bend as Source
import ./LabelFixture.bend as Labels
import ./ImageFixture.bend as Images
import ./BankFixture.bend as Bank
import ./Candidate.bend as Candidate
import ./Translate.bend as Translate
import ./Declarations.bend as Declarations
import ../mcs_formulas/Code.bend as BankCode
import ../mcs_formulas/Bank.bend as Admission
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../mcs_formulas/WellFormed.bend as WF
import ../mcs_family/Occurrence.bend as Occurrence
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic

def code() -> BankCode.Code<Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows>:
  Declarations.bank(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,Source.family(),Source.roles(),Labels.labels(),Images.code(),Bank.code())

def formula(+id: Source.Maps()) -> Formula.Code<Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef>:
  Formula.translate(Unit,Bank.vertices,Bank.arrows,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Bank.formula(id),Images.label())

# [proof->req~clafer-gluing-examples~1]
def admission() -> Admission.Admission(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.arity,Images.graph(),code()):
  Declarations.admission(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.arity,Source.family(),Source.roles(),Labels.labels(),Images.code(),Bank.code(),Bank.signature(),Images.inputs(),Bank.admission())

# [proof->req~clafer-gluing-examples~1]
def hom() -> Diagram.Hom<Unit,Bank.vertices,Bank.arrows,Bank.arity,Source.Owner,Source.Maps(),Bool,Labels.MapRef,Source.graph(),Images.graph(),BankCode.Member(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.code()),BankCode.Member(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,code())>:
  Declarations.label_hom(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.arity,Source.family(),Source.roles(),Labels.labels(),Images.code(),Bank.code(),Bank.signature(),Images.inputs(),Images.inputs())

# [proof->req~clafer-gluing-examples~1]
def declared(+id: Source.Maps()) -> Diagram.Declared(Unit,Bank.vertices,Bank.arrows,Bank.arity,Bool,Labels.MapRef,Images.graph(),BankCode.Member(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,code()),Unit{},Formula.binding(Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef,formula(id))):
  Translate.preserves(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.arity,Bool,Labels.MapRef,Bank.code(),Source.graph(),Images.graph(),Images.label(),Bank.signature(),Images.label_valid(),Unit{},Bank.binding(id),
    (Bank.binding_valid(id),BankCode.contains(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.code(),id,Bank.formula(id),{==})))

# [proof->req~clafer-gluing-examples~1]
def preimage(+id: Source.Maps()) -> Translate.Preimage<Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef,Bank.code(),Images.label(),formula(id)>:
  Declarations.declared_image(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,Source.family(),Source.roles(),Labels.labels(),Images.code(),Bank.code(),Unit{},Formula.binding(Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef,formula(id)),Bank.live(),
    BankCode.contains(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,code(),id,formula(id),{==}))

def same_vertex(+v: Bank.Vertex) -> {Labels.class_ref(Bank.vertex(Source.left_head(),v)) == Labels.class_ref(Bank.vertex(Source.right_head(),v)) : Bool}:
  match v:
    case Bank.SourceNode{}: {==}
    case Bank.TargetNode{}: {==}
    case Bank.IsolatedNode{}: {==}

# The equality includes the isolated owner assignment, as well as both
# repeated original arrows and the source/target vertices.
# [proof->req~clafer-gluing-examples~1]
def head_collision() -> Formula.Same(Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef,formula(Source.left_head()),formula(Source.right_head())):
  ({==},(same_vertex,index => {==}))

# [proof->req~clafer-gluing-examples~1]
def head_bags() -> Arguments.SameBag(Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef,formula(Source.left_head()),formula(Source.right_head())):
  Bag.refl(Box.Box<Bool>,Labels.MapRef,Fn.Code{x => Labels.MergedHead{}})

def is_left(owner: Source.Owner) -> Bool:
  match owner:
    case Source.Root{}: False{}
    case Source.Left{}: True{}
    case Source.Right{}: False{}

# [proof->req~clafer-gluing-examples~1]
def heads_distinct(same: {Source.left_head() == Source.right_head() : Source.Maps()}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},Equal.cong(Source.Owner,Bool,is_left,Source.Left{},Source.Right{},Occurrence.owner_unique(Source.Owner,Source.family(),Source.left_head(),Source.right_head(),same))))

# [proof->req~clafer-gluing-examples~1]
def translated_key_rejected(key: WF.LiteralKey(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,code())) -> Empty:
  heads_distinct(key(Source.left_head(),Source.right_head(),{==},head_bags()))

def candidate_code() -> BankCode.Code<Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows>:
  Translate.code(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef,Bank.code(),Candidate.label())

# [proof->req~clafer-gluing-examples~1]
def candidate_admission() -> Admission.Admission(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.arity,Images.graph(),candidate_code()):
  Translate.admission(Source.Owner,Source.Owner,Source.Maps(),Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.arity,Bool,Labels.MapRef,Bank.code(),Source.graph(),Images.graph(),Candidate.label(),Bank.signature(),Candidate.valid(),Bank.admission())

def edge_from(+formula: Formula.Code<Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef>,valid: Formula.Valid(Unit,Bank.vertices,Bank.arrows,Bank.arity,Bool,Labels.MapRef,Images.graph(),formula),+index: Bool) -> Labels.MapRef:
  match formula:
    case Formula.Formula{p,b}:
      Fn.observe(Box.Box<Bool>,Labels.MapRef,Arguments.evaluation(Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef,Formula.Formula{p,b}),Box.Box{index},Arguments.realizes(Unit,Bank.vertices,Bank.arrows,Bank.arity,Bool,Labels.MapRef,Images.graph(),Formula.Formula{p,b},valid))

def vertex_from(+formula: Formula.Code<Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef>,valid: Formula.Valid(Unit,Bank.vertices,Bank.arrows,Bank.arity,Bool,Labels.MapRef,Images.graph(),formula),+v: Bank.Vertex) -> Bool:
  match formula:
    case Formula.Formula{p,b}:
      match b:
        case Graph.Code{vertices,edges}:
          match valid:
            case (values,arrows): Fn.observe(Bank.Vertex,Bool,vertices,v,values)

def observed_edge(-bank: BankCode.Code<Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows>,-id: Source.Maps(),value: Admission.At(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.arity,Images.graph(),bank,id),+index: Bool) -> Labels.MapRef:
  match value:
    case (formula,(observed,valid)): edge_from(formula,valid,index)

def observed_vertex(-bank: BankCode.Code<Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows>,-id: Source.Maps(),value: Admission.At(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,Bank.arity,Images.graph(),bank,id),+v: Bank.Vertex) -> Bool:
  match value:
    case (formula,(observed,valid)): vertex_from(formula,valid,v)

def edge(+id: Source.Maps(),+index: Bool) -> Labels.MapRef:
  observed_edge(code(),id,admission()(id),index)

def isolated(+id: Source.Maps()) -> Bool:
  observed_vertex(code(),id,admission()(id),Bank.IsolatedNode{})

def candidate_edge(+id: Source.Maps(),+index: Bool) -> Labels.MapRef:
  observed_edge(candidate_code(),id,candidate_admission()(id),index)

# [proof->req~clafer-gluing-examples~1]
def image_member(+id: Source.Maps()) -> BankCode.Member(Source.Owner,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,code(),Unit{},Formula.binding(Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef,formula(id))):
  Declarations.image_declared(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,Source.family(),Source.roles(),Labels.labels(),Images.code(),Bank.code(),Unit{},Formula.binding(Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef,formula(id)),preimage(id))

def diagram() -> Diagram.Object<Unit,Bank.vertices,Bank.arrows,Bool,Labels.MapRef>:
  Declarations.diagram(Source.Owner,Source.Owner,Bool,Labels.MapRef,Bool,Labels.MapRef,Source.Maps(),Unit,Bank.vertices,Bank.arrows,Source.family(),Source.roles(),Labels.labels(),Images.code(),Bank.code(),Images.graph_valid())
