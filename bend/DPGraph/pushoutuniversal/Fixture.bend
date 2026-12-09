import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../pushout/Bank.bend as Bank
import ../pushout/Union.bend as Union
import ../pushout/Fixture.bend as DataFixture
import ./Carrier.bend as Carrier
import ./Lift.bend as Lift
import ./Identity.bend as Identity
import ./Candidate.bend as Candidate

def Vertices(p: Unit) -> Data:
  Bool

def Edges(p: Unit) -> Data:
  Unit

def Indices(p: Unit) -> Data:
  Nat

def arity(p: Unit) -> Graph.Shape<Bool,Unit>:
  Graph.Shape{Fn.Code{x => False{}},Fn.Code{x => False{}}}

def signature() -> Diagram.Signature<Unit,Vertices,Edges,arity>:
  Diagram.Signature{p => (arity(p),({==},(e => (False{},{==}),e => (False{},{==}))))}

def source() -> Graph.Shape<Nat,Bool>:
  Graph.Shape{Fn.Code{x => 0n},Fn.Code{x => 0n}}

def point() -> Graph.Shape<Nat,Unit>:
  Candidate.shape()

def endpoints() -> Graph.ShapeValid(Nat,Unit,point()):
  (x => (0n,{==}),x => (0n,{==}))

def original() -> Graph.Code<Nat,Bool,Nat,Unit>:
  Graph.Code{Fn.identity(Nat),Fn.Code{x => Unit{}}}

def original_valid() -> Graph.Valid(Nat,Bool,Nat,Unit,source(),point(),original()):
  (x => (x,{==}),e => (Unit{},({==},({==},{==}))))

def canonical_vertex(+n: Nat, x: Bool) -> Nat:
  match x:
    case False{}:
      0n
    case True{}:
      n

def left() -> Bank.Code<Unit,Vertices,Edges,Nat,Unit,Indices>:
  Bank.Code{p => n => x => canonical_vertex(n,x),p => n => e => Unit{}}

def right() -> Bank.Code<Unit,Vertices,Edges,Nat,Bool,Indices>:
  Bank.Code{p => n => x => canonical_vertex(n,x),p => n => e => False{}}

def left_valid() -> Bank.Valid(Unit,Vertices,Edges,arity,Nat,Unit,Indices,point(),left()):
  p => n => (x => (canonical_vertex(n,x),{==}),e => (Unit{},({==},({==},{==}))))

def right_valid() -> Bank.Valid(Unit,Vertices,Edges,arity,Nat,Bool,Indices,source(),right()):
  p => n => (x => (canonical_vertex(n,x),{==}),e => (False{},({==},({==},{==}))))

def Member(p: Unit, b: Graph.Code<Bool,Unit,Nat,Unit>) -> Type:
  Union.Member(Unit,Vertices,Edges,Nat,Unit,Nat,Bool,Nat,Unit,Indices,Indices,left(),right(),Graph.identity(Nat,Unit),original(),p,b)

def Q(p: Unit, b: Graph.Code<Bool,Unit,Nat,Unit>) -> Type:
  Unit

def respects() -> Diagram.Extensional(Unit,Vertices,Edges,Nat,Unit,Q):
  p => b => c => same => member => Unit{}

def desired(x: Nat) -> Nat:
  match x:
    case 0n:
      0n
    case 1n+n:
      3n+n

def target_left() -> Graph.Code<Nat,Unit,Nat,Unit>:
  Graph.Code{Fn.Code{desired},Fn.identity(Unit)}

def target_left_valid() -> Graph.Valid(Nat,Unit,Nat,Unit,point(),point(),target_left()):
  (x => (desired(x),{==}),e => (e,({==},({==},{==}))))

def target_right() -> Graph.Code<Nat,Bool,Nat,Unit>:
  Graph.compose(Nat,Bool,Nat,Unit,Nat,Unit,original(),target_left())

def target_right_valid() -> Graph.Valid(Nat,Bool,Nat,Unit,source(),point(),target_right()):
  Graph.valid_compose(Nat,Bool,Nat,Unit,Nat,Unit,source(),point(),point(),original(),target_left(),original_valid(),target_left_valid())

def left_preserves(+p: Unit, +b: Graph.Code<Bool,Unit,Nat,Unit>, dec: Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Unit,point(),Bank.Member(Unit,Vertices,Edges,Nat,Unit,Indices,left()),p,b)) ->
    Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Unit,point(),Q,p,Graph.compose(Bool,Unit,Nat,Unit,Nat,Unit,b,target_left())):
  match dec:
    case (valid,member):
      (Graph.valid_compose(Bool,Unit,Nat,Unit,Nat,Unit,arity(p),point(),point(),b,target_left(),valid,target_left_valid()),Unit{})

def right_preserves(+p: Unit, +b: Graph.Code<Bool,Unit,Nat,Bool>, dec: Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Bool,source(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,right()),p,b)) ->
    Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Unit,point(),Q,p,Graph.compose(Bool,Unit,Nat,Bool,Nat,Unit,b,target_right())):
  match dec:
    case (valid,member):
      (Graph.valid_compose(Bool,Unit,Nat,Bool,Nat,Unit,arity(p),source(),point(),b,target_right(),valid,target_right_valid()),Unit{})

def first() -> Diagram.Hom<Unit,Vertices,Edges,arity,Nat,Unit,Nat,Unit,point(),point(),Bank.Member(Unit,Vertices,Edges,Nat,Unit,Indices,left()),Q>:
  Diagram.Hom{target_left(),target_left_valid(),left_preserves}

def second() -> Diagram.Hom<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Unit,source(),point(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,right()),Q>:
  Diagram.Hom{target_right(),target_right_valid(),right_preserves}

def square() -> Graph.Same(Nat,Bool,Nat,Unit,
    Graph.compose(Nat,Bool,Nat,Unit,Nat,Unit,original(),target_left()),
    Graph.compose(Nat,Bool,Nat,Bool,Nat,Unit,Graph.identity(Nat,Bool),target_right())):
  Graph.sym(Nat,Bool,Nat,Unit,Graph.compose(Nat,Bool,Nat,Bool,Nat,Unit,Graph.identity(Nat,Bool),target_right()),target_right(),Graph.identity_left(Nat,Bool,Nat,Unit,target_right()))

# Concrete inhabitation of the full, arbitrary-target universal property.
# [proof->req~dpgraph-pushout-universal~1]
def universal() -> Carrier.Universal<Nat,Bool,Nat,Unit,Nat,Bool,Nat,Unit,point(),source(),point(),original(),Graph.identity(Nat,Bool),Graph.identity(Nat,Unit),original()>:
  Identity.universal(Nat,Bool,Nat,Unit,source(),point(),original(),endpoints(),original_valid())

# The original noninjective map is a genuine declaration-preserving morphism.
def input_preserves(+p: Unit, +b: Graph.Code<Bool,Unit,Nat,Bool>, dec: Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Bool,source(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,right()),p,b)) ->
    Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Unit,point(),Bank.Member(Unit,Vertices,Edges,Nat,Unit,Indices,left()),p,Graph.compose(Bool,Unit,Nat,Bool,Nat,Unit,b,original())):
  match dec:
    case (valid,member):
      match member:
        case (+n,same):
          (Graph.valid_compose(Bool,Unit,Nat,Bool,Nat,Unit,arity(p),source(),point(),b,original(),valid,original_valid()),
            (n,Graph.post_cong(Bool,Unit,Nat,Bool,Nat,Unit,Bank.binding(Unit,Vertices,Edges,Nat,Bool,Indices,right(),p,n),b,original(),same)))

# [proof->req~dpgraph-morphisms~1]
def input_hom() -> Diagram.Hom<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Unit,source(),point(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,right()),Bank.Member(Unit,Vertices,Edges,Nat,Unit,Indices,left())>:
  Diagram.Hom{original(),original_valid(),input_preserves}

# [proof->req~dpgraph-pushout-universal~1]
def mediated() -> Lift.Mediated<Unit,Vertices,Edges,arity,Nat,Unit,Nat,Bool,Nat,Unit,Nat,Unit,Indices,Indices,point(),source(),point(),point(),left(),right(),Graph.identity(Nat,Unit),original(),target_left(),target_right(),Q>:
  Lift.for_cocone(Unit,Vertices,Edges,arity,Nat,Unit,Nat,Bool,Nat,Unit,Nat,Unit,Indices,Indices,point(),source(),point(),point(),left(),right(),Graph.identity(Nat,Unit),original(),Q,Nat,Bool,source(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,right()),input_hom(),Diagram.identity(Unit,Vertices,Edges,arity,Nat,Bool,source(),Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,right())),
    signature(),(left_valid(),left_valid()),(right_valid(),right_valid()),endpoints(),respects(),first(),second(),target_left_valid(),target_right_valid(),(square(),square()),universal())

def mediator() -> Diagram.Hom<Unit,Vertices,Edges,arity,Nat,Unit,Nat,Unit,point(),point(),Union.Member(Unit,Vertices,Edges,Nat,Unit,Nat,Bool,Nat,Unit,Indices,Indices,left(),right(),Graph.identity(Nat,Unit),original()),Q>:
  Lift.hom(Unit,Vertices,Edges,arity,Nat,Unit,Nat,Bool,Nat,Unit,Nat,Unit,Indices,Indices,point(),source(),point(),point(),left(),right(),Graph.identity(Nat,Unit),original(),target_left(),target_right(),Q,mediated())

# An actual alternative DP morphism remains well typed even if its isolated
# vertex action is mutated. The fixed factorization law selects the mediator.
def candidate_preserves(+p: Unit, +b: Graph.Code<Bool,Unit,Nat,Unit>, dec: Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Unit,point(),Union.Member(Unit,Vertices,Edges,Nat,Unit,Nat,Bool,Nat,Unit,Indices,Indices,left(),right(),Graph.identity(Nat,Unit),original()),p,b)) ->
    Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Unit,point(),Q,p,Graph.compose(Bool,Unit,Nat,Unit,Nat,Unit,b,Candidate.code())):
  match dec:
    case (valid,member):
      (Graph.valid_compose(Bool,Unit,Nat,Unit,Nat,Unit,arity(p),point(),point(),b,Candidate.code(),valid,Candidate.valid()),Unit{})

def candidate() -> Diagram.Hom<Unit,Vertices,Edges,arity,Nat,Unit,Nat,Unit,point(),point(),Union.Member(Unit,Vertices,Edges,Nat,Unit,Nat,Bool,Nat,Unit,Indices,Indices,left(),right(),Graph.identity(Nat,Unit),original()),Q>:
  Diagram.Hom{Candidate.code(),Candidate.valid(),candidate_preserves}

def observe(+x: Nat, hom: Diagram.Hom<Unit,Vertices,Edges,arity,Nat,Unit,Nat,Unit,point(),point(),Union.Member(Unit,Vertices,Edges,Nat,Unit,Nat,Bool,Nat,Unit,Indices,Indices,left(),right(),Graph.identity(Nat,Unit),original()),Q>) -> Nat:
  match hom:
    case Diagram.Hom{code,valid,preserves}:
      match code:
        case Graph.Code{vc,ec}:
          match valid:
            case (vertices,edges):
              Fn.observe(Nat,Nat,vc,x,vertices)

def main() -> List<&2,Nat>:
  [observe(1n,candidate()),observe(1n,mediator()),observe(0n,mediator()),observe(3n,mediator())]

# [proof->req~dpgraph-pushout-universal~1]
def left_declaration(+n: Nat) -> Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Unit,point(),
    Union.Member(Unit,Vertices,Edges,Nat,Unit,Nat,Bool,Nat,Unit,Indices,Indices,left(),right(),Graph.identity(Nat,Unit),original()),
    Unit{},Bank.binding(Unit,Vertices,Edges,Nat,Unit,Indices,left(),Unit{},n)):
  Union.left_preserves(Unit,Vertices,Edges,Nat,Unit,Nat,Bool,Nat,Unit,Indices,Indices,left(),right(),Graph.identity(Nat,Unit),original(),arity,point(),source(),point(),signature(),Graph.valid_identity(Nat,Unit,point()),Unit{},Bank.binding(Unit,Vertices,Edges,Nat,Unit,Indices,left(),Unit{},n),
    Bank.declared(Unit,Vertices,Edges,arity,Nat,Unit,Indices,point(),left(),left_valid(),Unit{},n))

# [proof->req~dpgraph-pushout-universal~1]
def right_declaration(+n: Nat) -> Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Unit,point(),
    Union.Member(Unit,Vertices,Edges,Nat,Unit,Nat,Bool,Nat,Unit,Indices,Indices,left(),right(),Graph.identity(Nat,Unit),original()),
    Unit{},Bank.binding(Unit,Vertices,Edges,Nat,Unit,Indices,left(),Unit{},n)):
  Union.right_preserves(Unit,Vertices,Edges,Nat,Unit,Nat,Bool,Nat,Unit,Indices,Indices,left(),right(),Graph.identity(Nat,Unit),original(),arity,point(),source(),point(),signature(),original_valid(),Unit{},Bank.binding(Unit,Vertices,Edges,Nat,Bool,Indices,right(),Unit{},n),
    Bank.declared(Unit,Vertices,Edges,arity,Nat,Bool,Indices,source(),right(),right_valid(),Unit{},n))

def ZeroOnly(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Empty

def zero_three(eq: {0n == 3n : Nat}) -> Empty:
  %eq : ZeroOnly(_)
  Unit{}

# A graph-valid map can still fail the full factorization on an isolated vertex.
def bad() -> Graph.Code<Nat,Unit,Nat,Unit>:
  Graph.Code{Fn.Code{x => 0n},Fn.identity(Unit)}

def bad_valid() -> Graph.Valid(Nat,Unit,Nat,Unit,point(),point(),bad()):
  (x => (0n,{==}),e => (e,({==},({==},{==}))))

# [proof->req~dpgraph-pushout-universal~1]
def bad_rejected(factor: Graph.Same(Nat,Unit,Nat,Unit,
    Graph.compose(Nat,Unit,Nat,Unit,Nat,Unit,Graph.identity(Nat,Unit),bad()),target_left())) -> Empty:
  match factor:
    case (vertices,edges):
      zero_three(vertices(1n))

# A target pair with the right action omitted is not a compatible cocone.
# [proof->req~dpgraph-pushout-universal~1]
def missing_right_rejected(compatible: Graph.Same(Nat,Bool,Nat,Unit,
    Graph.compose(Nat,Bool,Nat,Unit,Nat,Unit,original(),target_left()),
    Graph.compose(Nat,Bool,Nat,Unit,Nat,Unit,original(),bad()))) -> Empty:
  match compatible:
    case (vertices,edges):
      zero_three(Equal.sym(Nat,3n,0n,vertices(1n)))

# The two original edge identities collapse; vertices remain an infinite carrier.
# [proof->req~dpgraph-pushout-universal~1]
def edge_noninjective(injective: @+x: Bool -> @+y: Bool ->
    Fn.At(Bool,Unit,Graph.edge_code(Nat,Bool,Nat,Unit,original()),x,Unit{}) ->
    Fn.At(Bool,Unit,Graph.edge_code(Nat,Bool,Nat,Unit,original()),y,Unit{}) -> {x == y : Bool}) -> Empty:
  DataFixture.false_true(injective(False{},True{},{==},{==}))

