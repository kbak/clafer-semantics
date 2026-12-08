import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ../semantic/Fixture.bend as Infinite
import ../restriction/Model.bend as Model
import ./Transport.bend as Transport

# Infinite vertices with parallel arrows. All valid bindings are declared and
# the explicit interpretation is true. This isolates the inverse-direction laws.
def shape(-E: Data) -> Graph.Shape<Nat,E>:
  Graph.Shape{Fn.Code{x => 0n},Fn.Code{x => 1n}}

def Members(-E: Data, p: Unit, b: Graph.Code<Nat,Bool,Nat,E>) -> Type:
  Unit

def Meaning(p: Unit, b: Graph.Code<Nat,Bool,Nat,Bool>) -> Type:
  Unit

def Hom(-E: Data, -F: Data) -> Type:
  Diagram.Hom<Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,E,Nat,F,shape(E),shape(F),p => b => Members(E,p,b),p => b => Members(F,p,b)>

def Models(-E: Data) -> Type:
  Model.Model<Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,E,Nat,Bool,shape(E),shape(Bool),p => b => Members(E,p,b),Meaning>

def map(-E: Data, m: Models(E)) -> Graph.Code<Nat,E,Nat,Bool>:
  Model.underlying(Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,E,Nat,Bool,shape(E),shape(Bool),p => b => Members(E,p,b),Meaning,m)

def same(-E: Data, m: Models(E), n: Models(E)) -> Type:
  Model.Same(Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,E,Nat,Bool,shape(E),shape(Bool),p => b => Members(E,p,b),Meaning,m,n)

def model(-E: Data, +code: Graph.Code<Nat,E,Nat,Bool>,
          valid: Graph.Valid(Nat,E,Nat,Bool,shape(E),shape(Bool),code)) -> Models(E):
  Model.Model{code,valid,p => b => dec => Unit{}}

def preserves(-E: Data, -F: Data, +code: Graph.Code<Nat,E,Nat,F>,
              valid: Graph.Valid(Nat,E,Nat,F,shape(E),shape(F),code),
              +p: Unit, +b: Graph.Code<Nat,Bool,Nat,E>,
              dec: Diagram.Declared(Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,E,shape(E),p => b => Members(E,p,b),p,b)) ->
    Diagram.Declared(Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,F,shape(F),p => b => Members(F,p,b),p,Graph.compose(Nat,Bool,Nat,E,Nat,F,b,code)):
  match dec:
    case (bv,mem):
      (Graph.valid_compose(Nat,Bool,Nat,E,Nat,F,Infinite.arity(p),shape(E),shape(F),b,code,bv,valid),Unit{})

def section(+value: Bool) -> Graph.Code<Nat,Unit,Nat,Bool>:
  Graph.Code{Fn.Code{x => x},Fn.Code{x => value}}

def section_valid(+value: Bool) -> Graph.Valid(Nat,Unit,Nat,Bool,shape(Unit),shape(Bool),section(value)):
  (x => (x,{==}),x => (value,({==},({==},{==}))))

def projection() -> Hom(Bool,Unit):
  Diagram.Hom{Infinite.collapse(),Infinite.collapse_valid(),
    p => b => dec => preserves(Bool,Unit,Infinite.collapse(),Infinite.collapse_valid(),p,b,dec)}

def inclusion() -> Hom(Unit,Bool):
  Diagram.Hom{section(False{}),section_valid(False{}),
    p => b => dec => preserves(Unit,Bool,section(False{}),section_valid(False{}),p,b,dec)}

def unit_id(x: Unit) -> {Unit{} == x : Unit}:
  match x:
    case Unit{}:
      {==}

def split() -> Graph.Same(Nat,Unit,Nat,Unit,Graph.compose(Nat,Unit,Nat,Bool,Nat,Unit,section(False{}),Infinite.collapse()),Graph.identity(Nat,Unit)):
  (x => {==},x => unit_id(x))

def small(+value: Bool) -> Models(Unit):
  model(Unit,section(value),section_valid(value))

def identity() -> Models(Bool):
  model(Bool,Graph.identity(Nat,Bool),Graph.valid_identity(Nat,Bool,shape(Bool)))

def constant(+value: Bool) -> Models(Bool):
  model(Bool,Graph.Code{Fn.Code{x => x},Fn.Code{x => value}},
    (x => (x,{==}),x => (value,({==},({==},{==})))))

def restrict(-E: Data, -F: Data, f: Hom(E,F), m: Models(F)) -> Models(E):
  Model.reduct(Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,E,Nat,F,Nat,Bool,shape(E),shape(F),shape(Bool),p => b => Members(E,p,b),p => b => Members(F,p,b),Meaning,f,m)

# These are direct applications of the generic laws, with a proper split map.
# [proof->req~model-reduct-injective~1]
def projection_injective(m: Models(Unit), n: Models(Unit),
                         eq: same(Bool,restrict(Bool,Unit,projection(),m),restrict(Bool,Unit,projection(),n))) -> same(Unit,m,n):
  Transport.injective(Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,Bool,Nat,Unit,Nat,Bool,shape(Bool),shape(Unit),shape(Bool),p => b => Members(Bool,p,b),p => b => Members(Unit,p,b),Meaning,projection(),inclusion(),split(),m,n,eq)

# [proof->req~model-reduct-surjective~1]
def inclusion_surjective(m: Models(Unit)) ->
    &n: Models(Bool) -> same(Unit,restrict(Unit,Bool,inclusion(),n),m):
  Transport.preimage(Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,Unit,Nat,Bool,Nat,Bool,shape(Unit),shape(Bool),shape(Bool),p => b => Members(Unit,p,b),p => b => Members(Bool,p,b),Meaning,inclusion(),projection(),split(),m)

def preimage_model(-m: Models(Unit), pair: &n: Models(Bool) -> same(Unit,restrict(Unit,Bool,inclusion(),n),m)) -> Models(Bool):
  match pair:
    case (n,eq):
      n

# The candidate is the certified witness returned by the universal theorem.
def candidate() -> Models(Bool):
  preimage_model(small(True{}),inclusion_surjective(small(True{})))

def identity_constant_distinct(eq: same(Bool,identity(),constant(False{}))) -> Empty:
  match eq:
    case (vertices,edges):
      Infinite.false_true(Equal.sym(Bool,True{},False{},edges(True{})))

# [proof->req~model-reduct-injective~1]
def inclusion_not_injective(injective: @m: Models(Bool) -> @n: Models(Bool) ->
                            same(Unit,restrict(Unit,Bool,inclusion(),m),restrict(Unit,Bool,inclusion(),n)) -> same(Bool,m,n)) -> Empty:
  identity_constant_distinct(injective(identity(),constant(False{}),(x => {==},x => {==})))

def not_self(+b: Bool, eq: {b == Bool.not(b) : Bool}) -> Empty:
  match b:
    case False{}:
      Infinite.false_true(eq)
    case True{}:
      Infinite.false_true(Equal.sym(Bool,True{},False{},eq))

def no_preimage_step(+code: Graph.Code<Nat,Unit,Nat,Bool>,
                     eq: Graph.Same(Nat,Bool,Nat,Bool,Graph.compose(Nat,Bool,Nat,Unit,Nat,Bool,Infinite.collapse(),code),Graph.identity(Nat,Bool)),
                     r: Fn.RealizationAt(Unit,Bool,Graph.edge_code(Nat,Unit,Nat,Bool,code),Unit{})) -> Empty:
  match code:
    case Graph.Code{Fn.Code{v},Fn.Code{e}}:
      match eq:
        case (vertices,edges):
          match r:
            case (b,hy):
              +value: Bool = b
              # Challenge the alleged preimage at the opposite of its live image.
              # This consumes the affine pointwise proof exactly once.
              not_self(value,Equal.trans(Bool,value,e(Unit{}),Bool.not(value),hy,edges(Bool.not(value))))

def image(+code: Graph.Code<Nat,Unit,Nat,Bool>,
          valid: Graph.Valid(Nat,Unit,Nat,Bool,shape(Unit),shape(Bool),code)) ->
    Fn.RealizationAt(Unit,Bool,Graph.edge_code(Nat,Unit,Nat,Bool,code),Unit{}):
  match valid:
    case (vertices,edges):
      Graph.edge_value(Nat,Unit,Nat,Bool,shape(Unit),shape(Bool),code,Unit{},edges(Unit{}))

# [proof->req~model-reduct-surjective~1]
def projection_no_identity_preimage(m: Models(Unit), eq: same(Bool,restrict(Bool,Unit,projection(),m),identity())) -> Empty:
  match m:
    case Model.Model{code,valid,holds}:
      no_preimage_step(code,eq,image(code,valid))

# Live map observation, including the chosen preimage at both parallel edges.
def edge(+code: Graph.Code<Nat,Bool,Nat,Bool>,
         valid: Graph.Valid(Nat,Bool,Nat,Bool,shape(Bool),shape(Bool),code), +x: Bool) -> Bool:
  match valid:
    case (vertices,edges):
      Fn.observe(Bool,Bool,Graph.edge_code(Nat,Bool,Nat,Bool,code),x,
        e => Graph.edge_value(Nat,Bool,Nat,Bool,shape(Bool),shape(Bool),code,e,edges(e)))

def model_edge(m: Models(Bool), +x: Bool) -> Bool:
  match m:
    case Model.Model{code,valid,holds}:
      edge(code,valid,x)

def vertex(+code: Graph.Code<Nat,Bool,Nat,Bool>,
           valid: Graph.Valid(Nat,Bool,Nat,Bool,shape(Bool),shape(Bool),code), +x: Nat) -> Nat:
  match code:
    case Graph.Code{v,e}:
      match valid:
        case (vertices,edges):
          Fn.observe(Nat,Nat,v,x,vertices)

def model_vertex(m: Models(Bool), +x: Nat) -> Nat:
  match m:
    case Model.Model{code,valid,holds}:
      vertex(code,valid,x)

def reverse_split_fails(eq: Graph.Same(Nat,Bool,Nat,Bool,Graph.compose(Nat,Bool,Nat,Unit,Nat,Bool,Infinite.collapse(),section(False{})),Graph.identity(Nat,Bool))) -> Empty:
  match eq:
    case (vertices,edges):
      Infinite.false_true(edges(True{}))

def declaration() -> Diagram.Declared(Unit,Infinite.Vertices,Infinite.Arrows,Infinite.arity,Nat,Bool,shape(Bool),p => b => Members(Bool,p,b),Unit{},Graph.identity(Nat,Bool)):
  (Graph.valid_identity(Nat,Bool,shape(Bool)),Unit{})

def main() -> List<&2,Nat>:
  [Infinite.bool_tag(model_edge(candidate(),False{})),
   Infinite.bool_tag(model_edge(candidate(),True{})),
   Infinite.bool_tag(model_edge(identity(),True{})),
   Infinite.bool_tag(model_edge(constant(False{}),True{})),
   Infinite.bool_tag(model_edge(restrict(Bool,Unit,projection(),small(False{})),True{})),
   model_vertex(candidate(),5n)]
