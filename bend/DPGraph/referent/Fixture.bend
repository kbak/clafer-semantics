import Base
import ./Image.bend as Image
import ./Endpoint.bend as Endpoint
import ./Graph.bend as Used
import ./Declarations.bend as Declarations
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Semantics.bend as Semantics
import ../restriction/Model.bend as Model
import ../pushout/Bank.bend as Bank

type Vertex is Data:
  Vertex{+copy: Bool, +name: Nat}

type Arrow is Data:
  Arrow{+copy: Bool, +referent: Bool}

def vertex_ref(x: Vertex) -> Nat:
  match x:
    case Vertex{copy,name}:
      name

def arrow_ref(x: Arrow) -> Bool:
  match x:
    case Arrow{copy,referent}:
      referent

def source(x: Arrow) -> Vertex:
  match x:
    case Arrow{copy,referent}:
      Vertex{copy,0n}

def target(x: Arrow) -> Vertex:
  match x:
    case Arrow{copy,referent}:
      Vertex{copy,1n}

def original() -> Graph.Shape<Vertex,Arrow>:
  Graph.Shape{Fn.Code{source},Fn.Code{target}}

def vertices() -> Image.Code<Vertex,Nat,Nat>:
  Image.Code{Fn.Code{vertex_ref},Fn.identity(Nat),Fn.Code{n => Vertex{False{},n}}}

def arrows() -> Image.Code<Arrow,Bool,Bool>:
  Image.Code{Fn.Code{arrow_ref},Fn.identity(Bool),Fn.Code{b => Arrow{False{},b}}}

def vertex_live(+x: Vertex, +y: Vertex) -> Image.Images<Vertex,Nat,Fn.Code{vertex_ref},x,y>:
  Image.Images{vertex_ref(x),vertex_ref(y),{==},{==}}

def arrow_live(+x: Arrow, +y: Arrow) -> Image.Images<Arrow,Bool,Fn.Code{arrow_ref},x,y>:
  Image.Images{arrow_ref(x),arrow_ref(y),{==},{==}}

def vertices_valid() -> Image.Valid<Vertex,Nat,Nat,Fn.Code{vertex_ref},vertices()>:
  Image.Valid{vertex_live,Fn.realize_identity(Nat),n => (Vertex{False{},n},{==}),
    x => y => Image.Factors{{==},{==}},x => y => same => same,n => {==}}

def arrows_valid() -> Image.Valid<Arrow,Bool,Bool,Fn.Code{arrow_ref},arrows()>:
  Image.Valid{arrow_live,Fn.realize_identity(Bool),b => (Arrow{False{},b},{==}),
    x => y => Image.Factors{{==},{==}},x => y => same => same,b => {==}}

def source_respects(+x: Arrow, +y: Arrow, same: Image.Same(Arrow,Bool,Fn.Code{arrow_ref},x,y)) ->
    Image.Same(Vertex,Nat,Fn.Code{vertex_ref},source(x),source(y)):
  match x y:
    case Arrow{xc,xr} Arrow{yc,yr}:
      {==}

def target_respects(+x: Arrow, +y: Arrow, same: Image.Same(Arrow,Bool,Fn.Code{arrow_ref},x,y)) ->
    Image.Same(Vertex,Nat,Fn.Code{vertex_ref},target(x),target(y)):
  match x y:
    case Arrow{xc,xr} Arrow{yc,yr}:
      {==}

def incidence() -> Used.Incidence(Vertex,Arrow,Nat,Bool,original(),Fn.Code{vertex_ref},Fn.Code{arrow_ref}):
  (source_respects,target_respects)

def inputs() -> Used.Inputs<Vertex,Arrow,Nat,Bool,Nat,Bool,original(),Fn.Code{vertex_ref},Fn.Code{arrow_ref},vertices(),arrows()>:
  Used.Inputs{vertices_valid(),vertices_valid(),vertices_valid(),arrows_valid(),
    (x => y => Image.Images{source(x),source(y),{==},{==}},x => y => Image.Images{target(x),target(y),{==},{==}}),incidence()}

def used() -> Graph.Shape<Nat,Bool>:
  Used.shape(Vertex,Arrow,Nat,Bool,Nat,Bool,original(),vertices(),arrows())

def label() -> Graph.Code<Vertex,Arrow,Nat,Bool>:
  Used.label(Vertex,Arrow,Nat,Bool,Nat,Bool,vertices(),arrows())

# [proof->req~dpgraph-referent-image~1]
def label_valid() -> Graph.Valid(Vertex,Arrow,Nat,Bool,original(),used(),label()):
  Used.label_valid(Vertex,Arrow,Nat,Bool,Nat,Bool,original(),Fn.Code{vertex_ref},Fn.Code{arrow_ref},vertices(),arrows(),inputs())

def used_valid() -> Graph.ShapeValid(Nat,Bool,used()):
  Used.shape_valid(Vertex,Arrow,Nat,Bool,Nat,Bool,original(),vertices(),arrows(),
    (e => (source(e),{==}),e => (target(e),{==})),
    b => (Arrow{False{},b},{==}),b => (Arrow{False{},b},{==}),
    v => (vertex_ref(v),{==}),v => (vertex_ref(v),{==}))

# The candidate remains a valid graph map even if its arrow action collapses
# parallel referents. The independent law below requires the original identities.
def make_candidate(key: Fn.Code<Bool,Bool>) -> Graph.Code<Vertex,Arrow,Nat,Bool>:
  Graph.Code{Fn.Code{vertex_ref},Fn.compose(Arrow,Bool,Bool,Fn.Code{arrow_ref},key)}

def candidate_key(b: Bool) -> Bool:
  b

def candidate() -> Graph.Code<Vertex,Arrow,Nat,Bool>:
  make_candidate(Fn.Code{candidate_key})

def candidate_edge_finish(+key: Fn.Code<Bool,Bool>, e: Arrow,
                          out: Fn.RealizationAt(Bool,Bool,key,arrow_ref(e))) ->
    Graph.EdgeAt(Vertex,Arrow,Nat,Bool,original(),used(),make_candidate(key),e):
  match key e:
    case Fn.Code{key} Arrow{copy,ref}:
      match out:
        case (b,hb):
          (b,(hb,({==},{==})))

def make_candidate_valid(+key: Fn.Code<Bool,Bool>, live: Fn.Realizes(Bool,Bool,key)) ->
    Graph.Valid(Vertex,Arrow,Nat,Bool,original(),used(),make_candidate(key)):
  (v => (vertex_ref(v),{==}),e => candidate_edge_finish(key,e,live(arrow_ref(e))))

def candidate_valid() -> Graph.Valid(Vertex,Arrow,Nat,Bool,original(),used(),candidate()):
  make_candidate_valid(Fn.Code{candidate_key},b => (candidate_key(b),{==}))

# [proof->req~dpgraph-referent-image~1]
def shared_referent() -> Image.Same(Arrow,Bool,Image.label(Arrow,Bool,Bool,arrows()),Arrow{False{},True{}},Arrow{True{},True{}}):
  Image.same_backward(Arrow,Bool,Bool,Fn.Code{arrow_ref},arrows(),arrow_live,
    x => y => Image.Factors{{==},{==}},x => y => same => same,Arrow{False{},True{}},Arrow{True{},True{}},{==})

def bool_test(x: Bool) -> Type:
  match x:
    case False{}:
      Unit
    case True{}:
      Empty

def false_true(eq: {False{} == True{} : Bool}) -> Empty:
  %eq : bool_test(_)
  Unit{}

def nat_test(x: Nat) -> Type:
  match x:
    case Zero{}:
      Unit
    case Succ{pred}:
      Empty

def zero_one(eq: {0n == 1n : Nat}) -> Empty:
  %eq : nat_test(_)
  Unit{}

# [proof->req~dpgraph-referent-image~1]
def parallel_distinct(same: Image.Same(Arrow,Bool,Image.label(Arrow,Bool,Bool,arrows()),Arrow{False{},False{}},Arrow{True{},True{}})) -> Empty:
  false_true(same)

# The same arrow referent with inconsistent original target incidence is invalid.
def bad_target(x: Arrow) -> Vertex:
  match x:
    case Arrow{copy,referent}:
      match copy:
        case False{}:
          Vertex{False{},0n}
        case True{}:
          Vertex{True{},1n}

def bad() -> Graph.Shape<Vertex,Arrow>:
  Graph.Shape{Fn.Code{source},Fn.Code{bad_target}}

# [proof->req~dpgraph-referent-image~1]
def inconsistent_rejected(inc: Used.Incidence(Vertex,Arrow,Nat,Bool,bad(),Fn.Code{vertex_ref},Fn.Code{arrow_ref})) -> Empty:
  match inc:
    case (s,t):
      zero_one(t(Arrow{False{},False{}},Arrow{True{},False{}},{==}))

# Every Nat vertex is present, including isolated n=5; every used arrow returns
# an original occurrence, rather than merely a propositional membership proof.
# [proof->req~dpgraph-referent-image~1]
def vertex_preimage(+n: Nat) -> (&v: Vertex -> Image.EqAt(Vertex,Nat,Image.label(Vertex,Nat,Nat,vertices()),v,n)):
  Used.vertices_surjective(Vertex,Nat,Nat,Fn.Code{vertex_ref},vertices(),vertices_valid(),n)

# [proof->req~dpgraph-referent-image~1]
def arrow_preimage(+b: Bool) -> (&e: Arrow -> Image.EqAt(Arrow,Bool,Image.label(Arrow,Bool,Bool,arrows()),e,b)):
  Used.arrows_surjective(Arrow,Bool,Bool,Fn.Code{arrow_ref},arrows(),arrows_valid(),b)

def nat_at(-wanted: Nat, r: &n: Nat -> {n == wanted : Nat}) -> Nat:
  match r:
    case (n,same):
      n

def bool_nat(b: Bool) -> Nat:
  match b:
    case False{}:
      0n
    case True{}:
      1n

def read_vertex(+v: Vertex, valid: Graph.Valid(Vertex,Arrow,Nat,Bool,original(),used(),candidate())) -> Nat:
  match valid:
    case (vertices,edges):
      Fn.observe(Vertex,Nat,Graph.vertex_code(Vertex,Arrow,Nat,Bool,candidate()),v,vertices)

def read_arrow(+e: Arrow, valid: Graph.Valid(Vertex,Arrow,Nat,Bool,original(),used(),candidate())) -> Bool:
  match valid:
    case (vertices,edges):
      Fn.read_value(Bool,candidate_key(arrow_ref(e)),Graph.edge_value(Vertex,Arrow,Nat,Bool,original(),used(),candidate(),e,edges(e)))

def preimage_index(-n: Nat, r: &v: Vertex -> Image.EqAt(Vertex,Nat,Image.label(Vertex,Nat,Nat,vertices()),v,n)) -> Nat:
  match r:
    case (v,same):
      vertex_ref(v)

def read_source(+shape: Graph.Shape<Nat,Bool>, +b: Bool, valid: Graph.ShapeValid(Nat,Bool,shape)) -> Nat:
  match shape:
    case Graph.Shape{s,t}:
      match valid:
        case (ls,lt):
          Fn.observe(Bool,Nat,s,b,ls)

def read_target(+shape: Graph.Shape<Nat,Bool>, +b: Bool, valid: Graph.ShapeValid(Nat,Bool,shape)) -> Nat:
  match shape:
    case Graph.Shape{s,t}:
      match valid:
        case (ls,lt):
          Fn.observe(Bool,Nat,t,b,lt)
