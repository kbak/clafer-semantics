import Base
import ./Fixture.bend as Fixture
import ./Declarations.bend as Declarations
import ./Image.bend as Image
import ../signature/Index.bend as Index
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../restriction/Model.bend as Model
import ../pushout/Bank.bend as Bank

def Vertices(p: Unit) -> Data:
  Unit

def Edges(p: Unit) -> Data:
  Empty

def Indices(p: Unit) -> Data:
  Fixture.Vertex

def arity(p: Unit) -> Graph.Shape<Unit,Empty>:
  Graph.Shape{Fn.Code{x => Index.absurd(Unit,x)},Fn.Code{x => Index.absurd(Unit,x)}}

def signature() -> Diagram.Signature<Unit,Vertices,Edges,arity>:
  Diagram.Signature{p => (arity(p),({==},(x => Index.absurd(Fn.RealizationAt(Empty,Unit,Fn.Code{x => Index.absurd(Unit,x)},x),x),
    x => Index.absurd(Fn.RealizationAt(Empty,Unit,Fn.Code{x => Index.absurd(Unit,x)},x),x))))}

def point(i: Fixture.Vertex) -> Fixture.Vertex:
  match i:
    case Fixture.Vertex{copy,n}:
      Fixture.Vertex{copy,0n}

def bank() -> Bank.Code<Unit,Vertices,Edges,Fixture.Vertex,Fixture.Arrow,Indices>:
  Bank.Code{p => i => x => point(i),p => i => e => Index.absurd(Fixture.Arrow,e)}

def bank_valid() -> Bank.Valid(Unit,Vertices,Edges,arity,Fixture.Vertex,Fixture.Arrow,Indices,Fixture.original(),bank()):
  p => i => (x => (point(i),{==}),e => Index.absurd(Graph.EdgeAt(Unit,Empty,Fixture.Vertex,Fixture.Arrow,arity(p),Fixture.original(),Bank.binding(Unit,Vertices,Edges,Fixture.Vertex,Fixture.Arrow,Indices,bank(),p,i),e),e))

def target_bank() -> Bank.Code<Unit,Vertices,Edges,Nat,Bool,Indices>:
  Bank.translate(Unit,Vertices,Edges,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Indices,bank(),Fixture.label())

def target_valid() -> Bank.Valid(Unit,Vertices,Edges,arity,Nat,Bool,Indices,Fixture.used(),target_bank()):
  Bank.translate_valid(Unit,Vertices,Edges,arity,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Indices,Fixture.original(),Fixture.used(),bank(),Fixture.label(),signature(),bank_valid(),Fixture.label_valid())

def Source() -> (@p: Unit -> @b: Graph.Code<Unit,Empty,Fixture.Vertex,Fixture.Arrow> -> Type):
  Bank.Member(Unit,Vertices,Edges,Fixture.Vertex,Fixture.Arrow,Indices,bank())

def Target() -> (@p: Unit -> @b: Graph.Code<Unit,Empty,Nat,Bool> -> Type):
  Bank.Member(Unit,Vertices,Edges,Nat,Bool,Indices,target_bank())

# Repeated Nat indices and distinct original copy points all remain admitted.
def original_binding(+copy: Bool) -> Graph.Code<Unit,Empty,Fixture.Vertex,Fixture.Arrow>:
  Graph.Code{Fn.Code{x => Fixture.Vertex{copy,0n}},Fn.Code{e => Index.absurd(Fixture.Arrow,e)}}

def zero_binding() -> Graph.Code<Unit,Empty,Nat,Bool>:
  Graph.Code{Fn.Code{x => 0n},Fn.Code{e => Index.absurd(Bool,e)}}

# [proof->req~dpgraph-declaration-image~1]
def repeated(+copy: Bool, +n: Nat) -> Source()(Unit{},original_binding(copy)):
  (Fixture.Vertex{copy,n},(x => {==},e => Index.absurd({Index.absurd(Fixture.Arrow,e) == Index.absurd(Fixture.Arrow,e) : Fixture.Arrow},e)))

# [proof->req~dpgraph-declaration-image~1]
def collision(+copy: Bool, +n: Nat) -> Target()(Unit{},zero_binding()):
  (Fixture.Vertex{copy,n},(x => {==},e => Index.absurd({Fixture.arrow_ref(Index.absurd(Fixture.Arrow,e)) == Index.absurd(Bool,e) : Bool},e)))

def Meaning(p: Unit, b: Graph.Code<Unit,Empty,Nat,Bool>) -> Type:
  Image.EqAt(Unit,Nat,Graph.vertex_code(Unit,Empty,Nat,Bool,b),Unit{},0n)

def meaning_respects(+p: Unit, +b: Graph.Code<Unit,Empty,Nat,Bool>, +c: Graph.Code<Unit,Empty,Nat,Bool>,
                     same: Graph.Same(Unit,Empty,Nat,Bool,b,c), proof: Meaning(p,b)) -> Meaning(p,c):
  match b c:
    case Graph.Code{Fn.Code{bv},be} Graph.Code{Fn.Code{cv},ce}:
      match same:
        case (hv,he):
          Equal.trans(Nat,cv(Unit{}),bv(Unit{}),0n,Equal.sym(Nat,bv(Unit{}),cv(Unit{}),hv(Unit{})),proof)

def original_holds_at(+p: Unit, +b: Graph.Code<Unit,Empty,Fixture.Vertex,Fixture.Arrow>, +i: Fixture.Vertex,
                      same: Graph.Same(Unit,Empty,Fixture.Vertex,Fixture.Arrow,Bank.binding(Unit,Vertices,Edges,Fixture.Vertex,Fixture.Arrow,Indices,bank(),p,i),b)) ->
    Semantics.CodeSatisfies(Unit,Vertices,Edges,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Meaning,p,b,
      Graph.compose(Fixture.Vertex,Fixture.Arrow,Nat,Bool,Nat,Bool,Fixture.label(),Graph.identity(Nat,Bool))):
  match b i:
    case Graph.Code{Fn.Code{bv},be} Fixture.Vertex{copy,n}:
      match same:
        case (hv,he):
          Equal.cong(Fixture.Vertex,Nat,Fixture.vertex_ref,bv(Unit{}),Fixture.Vertex{copy,0n},Equal.sym(Fixture.Vertex,Fixture.Vertex{copy,0n},bv(Unit{}),hv(Unit{})))

def original_holds(+p: Unit, +b: Graph.Code<Unit,Empty,Fixture.Vertex,Fixture.Arrow>,
                   dec: Diagram.Declared(Unit,Vertices,Edges,arity,Fixture.Vertex,Fixture.Arrow,Fixture.original(),Source(),p,b)) ->
    Semantics.CodeSatisfies(Unit,Vertices,Edges,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Meaning,p,b,
      Graph.compose(Fixture.Vertex,Fixture.Arrow,Nat,Bool,Nat,Bool,Fixture.label(),Graph.identity(Nat,Bool))):
  match dec:
    case (valid,(i,same)):
      original_holds_at(p,b,i,same)

def labeling() -> Diagram.Hom<Unit,Vertices,Edges,arity,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Fixture.original(),Fixture.used(),Source(),Target()>:
  Declarations.hom(Unit,Vertices,Edges,arity,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Indices,Fixture.original(),Fixture.used(),bank(),Fixture.label(),signature(),Fixture.label_valid(),Fixture.label_valid())

# [proof->req~dpgraph-declaration-image~1]
def reflected() -> Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Fixture.used(),Fixture.used(),Target(),Meaning>:
  Declarations.reflect_model(Unit,Vertices,Edges,arity,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Nat,Bool,Indices,
    Fixture.original(),Fixture.used(),Fixture.used(),Meaning,bank(),Fixture.label(),Graph.identity(Nat,Bool),
    Graph.valid_identity(Nat,Bool,Fixture.used()),meaning_respects,bank_valid(),original_holds)

# [proof->req~dpgraph-declaration-image~1]
def restricted() -> Model.Model<Unit,Vertices,Edges,arity,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Fixture.original(),Fixture.used(),Source(),Meaning>:
  Model.reduct(Unit,Vertices,Edges,arity,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Nat,Bool,
    Fixture.original(),Fixture.used(),Fixture.used(),Source(),Target(),Meaning,labeling(),reflected())

# The full returned model retains an isolated vertex even outside declarations.
def read_model(+n: Nat, model: Model.Model<Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Fixture.used(),Fixture.used(),Target(),Meaning>) -> Nat:
  match model:
    case Model.Model{Graph.Code{v,e},(vertices,edges),holds}:
      Fn.observe(Nat,Nat,v,n,vertices)

# A declaration-preserving morphism to an enlarged target cannot reflect models.
def extra_binding() -> Graph.Code<Unit,Empty,Nat,Bool>:
  Graph.Code{Fn.Code{x => 1n},Fn.Code{e => Index.absurd(Bool,e)}}

def extra_valid() -> Graph.Valid(Unit,Empty,Nat,Bool,arity(Unit{}),Fixture.used(),extra_binding()):
  (x => (1n,{==}),e => Index.absurd(Graph.EdgeAt(Unit,Empty,Nat,Bool,arity(Unit{}),Fixture.used(),extra_binding(),e),e))

def Extra(p: Unit, b: Graph.Code<Unit,Empty,Nat,Bool>) -> Type:
  Unit

def extra_preserves(+p: Unit, +b: Graph.Code<Unit,Empty,Fixture.Vertex,Fixture.Arrow>,
                    dec: Diagram.Declared(Unit,Vertices,Edges,arity,Fixture.Vertex,Fixture.Arrow,Fixture.original(),Source(),p,b)) ->
    Diagram.Declared(Unit,Vertices,Edges,arity,Nat,Bool,Fixture.used(),Extra,p,Graph.compose(Unit,Empty,Fixture.Vertex,Fixture.Arrow,Nat,Bool,b,Fixture.label())):
  match dec:
    case (valid,member):
      (Bank.compose_at(Unit,Empty,Fixture.Vertex,Fixture.Arrow,Nat,Bool,arity(p),Fixture.original(),Fixture.used(),b,Fixture.label(),
        (arity(p),({==},(e => Index.absurd(Fn.RealizationAt(Empty,Unit,Fn.Code{x => Index.absurd(Unit,x)},e),e),e => Index.absurd(Fn.RealizationAt(Empty,Unit,Fn.Code{x => Index.absurd(Unit,x)},e),e)))),valid,Fixture.label_valid()),Unit{})

# [proof->req~dpgraph-declaration-image~1]
def extra_hom() -> Diagram.Hom<Unit,Vertices,Edges,arity,Fixture.Vertex,Fixture.Arrow,Nat,Bool,Fixture.original(),Fixture.used(),Source(),Extra>:
  Diagram.Hom{Fixture.label(),Fixture.label_valid(),extra_preserves}

# [proof->req~dpgraph-declaration-image~1]
def extra_rejected(holds: Model.IsModel(Unit,Vertices,Edges,arity,Nat,Bool,Nat,Bool,Fixture.used(),Extra,Meaning,Graph.identity(Nat,Bool))) -> Empty:
  Fixture.zero_one(Equal.sym(Nat,1n,0n,holds(Unit{},extra_binding(),(extra_valid(),Unit{}))))

# [impl->req~dpgraph-referent-image~1]
# [impl->req~dpgraph-declaration-image~1]
def observations() -> List<Nat>:
  [Fixture.read_vertex(Fixture.Vertex{True{},5n},Fixture.candidate_valid()),
   Fixture.bool_nat(Fixture.read_arrow(Fixture.Arrow{False{},False{}},Fixture.candidate_valid())),
   Fixture.bool_nat(Fixture.read_arrow(Fixture.Arrow{False{},True{}},Fixture.candidate_valid())),
   Fixture.bool_nat(Fixture.read_arrow(Fixture.Arrow{True{},True{}},Fixture.candidate_valid())),
   Fixture.read_source(Fixture.used(),True{},Fixture.used_valid()),
   Fixture.read_target(Fixture.used(),True{},Fixture.used_valid()),
   Fixture.preimage_index(5n,Fixture.vertex_preimage(5n)),read_model(5n,reflected())]

def main() -> List<Nat>:
  observations()
