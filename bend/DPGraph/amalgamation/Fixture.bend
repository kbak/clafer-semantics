import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../semantic/Fixture.bend as Logic
import ../restriction/Model.bend as Model
import ../pushout/Bank.bend as Bank
import ../pushout/Union.bend as Union
import ../pushout/Models.bend as Models
import ../pushoutuniversal/Carrier.bend as Carrier
import ../pushoutuniversal/Identity.bend as Identity
import ./Amalgamation.bend as Amalgamation
import ./Restriction.bend as Restriction
import ./Roundtrip.bend as Roundtrip

def Vertices(p: Unit) -> Data:
  Nat

def Edges(p: Unit) -> Data:
  Bool

def Indices(p: Unit) -> Data:
  Unit

# Two distinct parallel loops at zero; every positive natural is isolated.
def shape() -> Graph.Shape<Nat,Bool>:
  Graph.Shape{Fn.Code{e => 0n},Fn.Code{e => 0n}}

def arity(p: Unit) -> Graph.Shape<Nat,Bool>:
  shape()

def endpoints() -> Graph.ShapeValid(Nat,Bool,shape()):
  (e => (0n,{==}),e => (0n,{==}))

def signature() -> Diagram.Signature<Unit,Vertices,Edges,arity>:
  Diagram.Signature{p => (shape(),({==},endpoints()))}

def identity() -> Graph.Code<Nat,Bool,Nat,Bool>:
  Graph.identity(Nat,Bool)

def bank() -> Bank.Code<Unit,Vertices,Edges,Nat,Bool,Indices>:
  Bank.Code{p => i => x => x,p => i => e => e}

def bank_valid() -> Bank.Valid(Unit,Vertices,Edges,arity,Nat,Bool,Indices,shape(),bank()):
  p => i => Graph.valid_identity(Nat,Bool,shape())


# Nonidentity input and right cocone leg, preserving both parallel edges.
def collapse() -> Graph.Code<Nat,Bool,Nat,Bool>:
  Graph.Code{Fn.Code{x => 0n},Fn.identity(Bool)}

def collapse_valid() -> Graph.Valid(Nat,Bool,Nat,Bool,shape(),shape(),collapse()):
  (x => (0n,{==}),e => (e,({==},({==},{==}))))

def universal() -> Carrier.Universal<Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,shape(),shape(),shape(),collapse(),identity(),identity(),collapse()>:
  Identity.universal(Nat,Bool,Nat,Bool,shape(),shape(),collapse(),endpoints(),collapse_valid())


# Meaning is nontrivial, extensional, and does not constrain isolated vertices.
def Meaning(p: Unit, b: Graph.Code<Nat,Bool,Nat,Bool>) -> Type:
  match b:
    case Graph.Code{v,Fn.Code{e}}:
      @+x: Bool -> {e(x) == Bool.not(x) : Bool}

def meaning_respects(+p: Unit, +b: Graph.Code<Nat,Bool,Nat,Bool>, +c: Graph.Code<Nat,Bool,Nat,Bool>,
    same: Graph.Same(Nat,Bool,Nat,Bool,b,c), proof: Meaning(p,b)) -> Meaning(p,c):
  match b c:
    case Graph.Code{bv,Fn.Code{be}} Graph.Code{cv,Fn.Code{ce}}:
      match same:
        case (vertices,edges):
          x => Equal.trans(Bool,ce(x),be(x),Bool.not(x),Equal.sym(Bool,be(x),ce(x),edges(x)),proof(x))

def respects() -> Diagram.Extensional(Unit,Vertices,Edges,Nat,Bool,Meaning):
  p => b => c => same => proof => meaning_respects(p,b,c,same,proof)

def left_map() -> Graph.Code<Nat,Bool,Nat,Bool>:
  Graph.Code{Fn.identity(Nat),Fn.Code{Bool.not}}

def right_map() -> Graph.Code<Nat,Bool,Nat,Bool>:
  Graph.compose(Nat,Bool,Nat,Bool,Nat,Bool,collapse(),left_map())

def left_valid() -> Graph.Valid(Nat,Bool,Nat,Bool,shape(),shape(),left_map()):
  (x => (x,{==}),e => (Bool.not(e),({==},({==},{==}))))

def right_valid() -> Graph.Valid(Nat,Bool,Nat,Bool,shape(),shape(),right_map()):
  Graph.valid_compose(Nat,Bool,Nat,Bool,Nat,Bool,shape(),shape(),shape(),collapse(),left_map(),collapse_valid(),left_valid())

def holds_member(+p: Unit, +b: Graph.Code<Nat,Bool,Nat,Bool>, member: Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank())(p,b)) -> Meaning(p,Graph.compose(Nat,Bool,Nat,Bool,Nat,Bool,b,left_map())):
  match b:
    case Graph.Code{bv,Fn.Code{be}}:
      match member:
        case (i,(vertices,edges)):
          x => Equal.cong(Bool,Bool,Bool.not,be(x),x,Equal.sym(Bool,x,be(x),edges(x)))

def left_holds(+p: Unit, +b: Graph.Code<Nat,Bool,Nat,Bool>, declaration: Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Bool,shape(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),p,b)) ->
    Semantics.CodeSatisfies(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Meaning,p,b,left_map()):
  match declaration:
    case (valid,member):
      holds_member(p,b,member)

def right_holds(+p: Unit, +b: Graph.Code<Nat,Bool,Nat,Bool>, declaration: Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Bool,shape(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),p,b)) ->
    Semantics.CodeSatisfies(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Meaning,p,b,right_map()):
  match b:
    case Graph.Code{bv,Fn.Code{be}}:
      left_holds(p,b,declaration)

def left_model() -> Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),Meaning>:
  Model.Model{left_map(),left_valid(),p => b => declaration => left_holds(p,b,declaration)}

def right_model() -> Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),Meaning>:
  Model.Model{right_map(),right_valid(),p => b => declaration => right_holds(p,b,declaration)}

def agreement() -> Graph.Same(Nat,Bool,Nat,Bool,Graph.compose(Nat,Bool,Nat,Bool,Nat,Bool,collapse(),left_map()),Graph.compose(Nat,Bool,Nat,Bool,Nat,Bool,identity(),right_map())):
  Graph.refl(Nat,Bool,Nat,Bool,right_map())

def compatible() -> Models.Compatible<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,shape(),shape(),shape(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),Meaning,collapse(),identity()>:
  Models.Compatible{left_model(),right_model(),agreement()}

# The inverse uses the supplied carrier mediator and actual compatible models.
# [proof->req~dpgraph-model-amalgamation~1]
def amalgamated() -> Amalgamation.Amalgamated<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),left_map(),right_map(),Meaning>:
  Amalgamation.of_compatible(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),Meaning,Nat,Bool,collapse(),identity(),(bank_valid(),bank_valid()),(bank_valid(),bank_valid()),compatible(),left_valid(),right_valid(),agreement(),endpoints(),respects(),universal())

def amalgamated_model() -> Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),Meaning>:
  Amalgamation.model(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),left_map(),right_map(),Meaning,amalgamated())

def actual_code() -> Graph.Code<Nat,Bool,Nat,Bool>:
  Amalgamation.code(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),left_map(),right_map(),Meaning,amalgamated())

def actual_valid() -> Graph.Valid(Nat,Bool,Nat,Bool,shape(),shape(),actual_code()):
  left_valid()

# A fresh proof resource about the same fixed actual mediator map.
def model_holds(model: Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),Meaning>) ->
    Model.IsModel(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),Meaning,Model.underlying(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),Meaning,model)):
  match model:
    case Model.Model{code,valid,holds}:
      holds

# This actual returned model is the implementation action exercised by mutation.
def actual_holds() -> Model.IsModel(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),Meaning,actual_code()):
  model_holds(amalgamated_model())


def wrong_holds(+p: Unit, +b: Graph.Code<Nat,Bool,Nat,Bool>, declaration: Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Bool,shape(),Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),p,b)) ->
    Semantics.CodeSatisfies(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Meaning,p,b,right_map()):
  match b:
    case Graph.Code{bv,Fn.Code{be}}:
      actual_holds()(p,b,declaration)


def wrong_model() -> Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),Meaning>:
  Model.Model{right_map(),right_valid(),p => b => declaration => wrong_holds(p,b,declaration)}

def candidate() -> Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),Meaning>:
  amalgamated_model()

# Both translated images still satisfy Meaning after collapsing only vertices.

def forward() -> Restriction.Restricted<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),Meaning,Nat,Bool,collapse(),identity(),actual_code()>:
  Restriction.forward(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),Meaning,Nat,Bool,collapse(),identity(),actual_code(),(signature(),signature()),
    (Graph.valid_identity(Nat,Bool,shape()),Graph.valid_identity(Nat,Bool,shape())),(collapse_valid(),collapse_valid()),
    (actual_valid(),actual_valid()),(actual_holds(),actual_holds()),Graph.refl(Nat,Bool,Nat,Bool,collapse()))

# [proof->req~dpgraph-model-amalgamation~1]
def right_inverse() ->
    (Graph.Same(Nat,Bool,Nat,Bool,Restriction.left_code(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),Meaning,Nat,Bool,collapse(),identity(),actual_code(),forward()),left_map()) &
     Graph.Same(Nat,Bool,Nat,Bool,Restriction.right_code(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),Meaning,Nat,Bool,collapse(),identity(),actual_code(),forward()),right_map())):
  Roundtrip.right_inverse(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),Meaning,Nat,Bool,collapse(),identity(),compatible(),amalgamated(),forward())

def reconstructed() -> Amalgamation.Amalgamated<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),left_map(),right_map(),Meaning>:
  Amalgamation.of_compatible(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),Meaning,Nat,Bool,collapse(),identity(),(bank_valid(),bank_valid()),(bank_valid(),bank_valid()),Restriction.pair(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),Meaning,Nat,Bool,collapse(),identity(),actual_code(),forward()),left_valid(),right_valid(),agreement(),endpoints(),respects(),universal())

# [proof->req~dpgraph-model-amalgamation~1]
def left_inverse() -> Model.Same(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),Meaning,amalgamated_model(),Amalgamation.model(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),left_map(),right_map(),Meaning,reconstructed())):
  Roundtrip.left_inverse(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),Meaning,Nat,Bool,collapse(),identity(),amalgamated_model(),forward(),reconstructed())

def read_vertex(-P: @p: Unit -> @b: Graph.Code<Nat,Bool,Nat,Bool> -> Type, +n: Nat,
    model: Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),P,Meaning>) -> Nat:
  match model:
    case Model.Model{Graph.Code{v,e},(vertices,edges),holds}:
      Fn.observe(Nat,Nat,v,n,vertices)

def read_edge_code(+code: Graph.Code<Nat,Bool,Nat,Bool>, +e: Bool, live: Graph.Realizes(Nat,Bool,Nat,Bool,code)) -> Bool:
  match code:
    case Graph.Code{v,edges}:
      match live:
        case (vertices,edge_values):
          Fn.observe(Bool,Bool,edges,e,edge_values)

def read_edge(-P: @p: Unit -> @b: Graph.Code<Nat,Bool,Nat,Bool> -> Type, +e: Bool,
    model: Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),P,Meaning>) -> Bool:
  match model:
    case Model.Model{+code,valid,holds}:
      read_edge_code(code,e,Graph.realizes(Nat,Bool,Nat,Bool,shape(),shape(),code,valid))


def left_component(pair: Models.Compatible<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,shape(),shape(),shape(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),Meaning,collapse(),identity()>) ->
    Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),Meaning>:
  match pair:
    case Models.Compatible{left,right,agreement}:
      left

def right_component(pair: Models.Compatible<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,shape(),shape(),shape(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),Meaning,collapse(),identity()>) ->
    Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,shape(),shape(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),Meaning>:
  match pair:
    case Models.Compatible{left,right,agreement}:
      right

def restricted_left(+n: Nat) -> Nat:
  read_vertex(Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),n,left_component(Restriction.pair(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),Meaning,Nat,Bool,collapse(),identity(),actual_code(),forward())))

def restricted_right(+n: Nat) -> Nat:
  read_vertex(Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,bank()),n,right_component(Restriction.pair(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,shape(),shape(),shape(),shape(),bank(),bank(),identity(),collapse(),Meaning,Nat,Bool,collapse(),identity(),actual_code(),forward())))

def ZeroOnly(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+k:
      Empty

def zero_five(same: {0n == 5n : Nat}) -> Empty:
  %same : ZeroOnly(_)
  Unit{}

# Equal parallel-edge actions cannot excuse an incompatible isolated object.
def incompatible(same: Graph.Same(Nat,Bool,Nat,Bool,Graph.compose(Nat,Bool,Nat,Bool,Nat,Bool,collapse(),left_map()),Graph.compose(Nat,Bool,Nat,Bool,Nat,Bool,identity(),left_map()))) -> Empty:
  match same:
    case (vertices,edges):
      zero_five(vertices(5n))

def nonidentity(same: Graph.Same(Nat,Bool,Nat,Bool,collapse(),identity())) -> Empty:
  match same:
    case (vertices,edges):
      zero_five(vertices(5n))

def parallel_distinct(same: {read_edge(Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),False{},amalgamated_model()) == read_edge(Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),True{},amalgamated_model()) : Bool}) -> Empty:
  Logic.false_true(Equal.sym(Bool,True{},False{},same))

def main() -> List<&2,Nat>:
  [read_vertex(Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),5n,candidate()),Logic.bool_tag(read_edge(Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),False{},candidate())),Logic.bool_tag(read_edge(Union.Member(Unit,Vertices,Edges,Nat,Bool,Nat,Bool,Nat,Bool,Indices,Indices,bank(),bank(),identity(),collapse()),True{},candidate())),restricted_left(5n),restricted_right(5n)]
