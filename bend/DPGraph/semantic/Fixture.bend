import Base
import ./Function.bend as Fn
import ./Graph.bend as Graph
import ./Diagram.bend as Diagram

def Vertices(p: Unit) -> Data:
  Nat

def Arrows(p: Unit) -> Data:
  Bool

def source_shape() -> Graph.Shape<Nat,Bool>:
  Graph.Shape{Fn.Code{x => 0n},Fn.Code{x => 1n}}

def target_shape() -> Graph.Shape<Nat,Unit>:
  Graph.Shape{Fn.Code{x => 0n},Fn.Code{x => 1n}}

def arity(p: Unit) -> Graph.Shape<Nat,Bool>:
  source_shape()

def source_valid() -> Graph.ShapeValid(Nat,Bool,source_shape()):
  (x => (0n,{==}), x => (1n,{==}))

def target_valid() -> Graph.ShapeValid(Nat,Unit,target_shape()):
  (x => (0n,{==}), x => (1n,{==}))

def collapse() -> Graph.Code<Nat,Bool,Nat,Unit>:
  Graph.Code{Fn.Code{x => x},Fn.Code{x => Unit{}}}

def collapse_valid() -> Graph.Valid(Nat,Bool,Nat,Unit,source_shape(),target_shape(),collapse()):
  (x => (x,{==}),x => (Unit{},({==},({==},{==}))))

def Source(p: Unit, b: Graph.Code<Nat,Bool,Nat,Bool>) -> Type:
  Graph.Same(Nat,Bool,Nat,Bool,b,Graph.identity(Nat,Bool))

def Target(p: Unit, b: Graph.Code<Nat,Bool,Nat,Unit>) -> Type:
  Graph.Same(Nat,Bool,Nat,Unit,b,collapse())

def source_ext(+p: Unit, +b: Graph.Code<Nat,Bool,Nat,Bool>, +c: Graph.Code<Nat,Bool,Nat,Bool>,
               eq: Graph.Same(Nat,Bool,Nat,Bool,b,c), mem: Source(p,b)) -> Source(p,c):
  Graph.trans(Nat,Bool,Nat,Bool,c,b,Graph.identity(Nat,Bool),Graph.sym(Nat,Bool,Nat,Bool,b,c,eq),mem)

def target_ext(+p: Unit, +b: Graph.Code<Nat,Bool,Nat,Unit>, +c: Graph.Code<Nat,Bool,Nat,Unit>,
               eq: Graph.Same(Nat,Bool,Nat,Unit,b,c), mem: Target(p,b)) -> Target(p,c):
  Graph.trans(Nat,Bool,Nat,Unit,c,b,collapse(),Graph.sym(Nat,Bool,Nat,Unit,b,c,eq),mem)

def source_object() -> Diagram.Object<Unit,Vertices,Arrows,Nat,Bool>:
  Diagram.Object{source_shape(),source_valid(),Source,p => b => c => eq => mem => source_ext(p,b,c,eq,mem)}

def target_object() -> Diagram.Object<Unit,Vertices,Arrows,Nat,Unit>:
  Diagram.Object{target_shape(),target_valid(),Target,p => b => c => eq => mem => target_ext(p,b,c,eq,mem)}

def source_declaration() -> Diagram.Declared(Unit,Vertices,Arrows,arity,Nat,Bool,source_shape(),Source,Unit{},Graph.identity(Nat,Bool)):
  (Graph.valid_identity(Nat,Bool,source_shape()),Graph.refl(Nat,Bool,Nat,Bool,Graph.identity(Nat,Bool)))

def collapse_preserves(+p: Unit, +b: Graph.Code<Nat,Bool,Nat,Bool>,
                       dec: Diagram.Declared(Unit,Vertices,Arrows,arity,Nat,Bool,source_shape(),Source,p,b)) ->
    Diagram.Declared(Unit,Vertices,Arrows,arity,Nat,Unit,target_shape(),Target,p,Graph.compose(Nat,Bool,Nat,Bool,Nat,Unit,b,collapse())):
  match b:
    case Graph.Code{Fn.Code{bv},Fn.Code{be}}:
      match dec:
        case (valid,mem):
          (Graph.valid_compose(Nat,Bool,Nat,Bool,Nat,Unit,source_shape(),source_shape(),target_shape(),b,collapse(),valid,collapse_valid()),
           Graph.post_cong(Nat,Bool,Nat,Bool,Nat,Unit,b,Graph.identity(Nat,Bool),collapse(),mem))

def collapse_hom() -> Diagram.Hom<Unit,Vertices,Arrows,arity,Nat,Bool,Nat,Unit,source_shape(),target_shape(),Source,Target>:
  Diagram.Hom{collapse(),collapse_valid(),p => b => dec => collapse_preserves(p,b,dec)}

def Missing(p: Unit, b: Graph.Code<Nat,Bool,Nat,Unit>) -> Type:
  Empty

def missing_result(-p: Unit, -b: Graph.Code<Nat,Bool,Nat,Unit>,
                   dec: Diagram.Declared(Unit,Vertices,Arrows,arity,Nat,Unit,target_shape(),Missing,p,b)) -> Empty:
  match dec:
    case (valid,missing):
      missing

def no_missing(f: Diagram.Hom<Unit,Vertices,Arrows,arity,Nat,Bool,Nat,Unit,source_shape(),target_shape(),Source,Missing>) -> Empty:
  match f:
    case Diagram.Hom{code,valid,preserves}:
      missing_result(Unit{},Graph.compose(Nat,Bool,Nat,Bool,Nat,Unit,Graph.identity(Nat,Bool),code),
                     preserves(Unit{},Graph.identity(Nat,Bool),source_declaration()))

def Destination(present: Bool, p: Unit, b: Graph.Code<Nat,Bool,Nat,Unit>) -> Type:
  match present:
    case True{}:
      Target(p,b)
    case False{}:
      Empty

# Only the declaration presence varies; the candidate map is collapse_hom.
def accepts(present: Bool) -> Bool:
  present

def FalseOnly(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def false_true(eq: {False{} == True{} : Bool}) -> Empty:
  %eq : FalseOnly(_)
  Unit{}

def absurd(-A: Type, e: Empty) -> A:
  match e:

def vertex_read(+x: Nat, r: Graph.Valid(Nat,Bool,Nat,Unit,source_shape(),target_shape(),collapse())) -> Nat:
  match r:
    case (v,e):
      Fn.observe(Nat,Nat,Fn.Code{n => n},x,v)

def edge_read(+x: Bool, r: Graph.Valid(Nat,Bool,Nat,Unit,source_shape(),target_shape(),collapse())) -> Unit:
  match r:
    case (v,e):
      Fn.read_value(Unit,Unit{},Graph.edge_value(Nat,Bool,Nat,Unit,source_shape(),target_shape(),collapse(),x,e(x)))

def unit_tag(x: Unit) -> Nat:
  0n

def bool_tag(x: Bool) -> Nat:
  match x:
    case False{}:
      0n
    case True{}:
      1n

def main() -> List<&2,Nat>:
  [vertex_read(2n,collapse_valid()),unit_tag(edge_read(False{},collapse_valid())),
   unit_tag(edge_read(True{},collapse_valid())),bool_tag(accepts(False{})),bool_tag(accepts(True{}))]

# A different description of the same arrow action; equality is proved by
# observing each live input, without native equality of the two functions.
def by_case(x: Bool) -> Unit:
  match x:
    case False{}:
      Unit{}
    case True{}:
      Unit{}

def alternate() -> Graph.Code<Nat,Bool,Nat,Unit>:
  Graph.Code{Fn.Code{x => x},Fn.Code{by_case}}

def alternate_edge(x: Bool) -> Graph.EdgeAt(Nat,Bool,Nat,Unit,source_shape(),target_shape(),alternate(),x):
  match x:
    case False{}:
      (Unit{},({==},({==},{==})))
    case True{}:
      (Unit{},({==},({==},{==})))

def alternate_valid() -> Graph.Valid(Nat,Bool,Nat,Unit,source_shape(),target_shape(),alternate()):
  (x => (x,{==}),x => alternate_edge(x))

def same_edge(x: Bool) -> {Unit{} == by_case(x) : Unit}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

def same_alternate() -> Graph.Same(Nat,Bool,Nat,Unit,collapse(),alternate()):
  (x => {==},x => same_edge(x))

# These maps are incidence preserving but change genuine graph information.
def drop_parallel() -> Graph.Code<Nat,Bool,Nat,Bool>:
  Graph.Code{Fn.Code{x => x},Fn.Code{x => False{}}}

def shifted_tail(n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+p:
      3n+p

def shift_isolated(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      shifted_tail(p)

def changed_isolated() -> Graph.Code<Nat,Bool,Nat,Bool>:
  Graph.Code{Fn.Code{shift_isolated},Fn.Code{x => x}}

def reject_parallel(eq: Graph.Same(Nat,Bool,Nat,Bool,Graph.identity(Nat,Bool),drop_parallel())) -> Empty:
  match eq:
    case (vertices,edges):
      false_true(Equal.sym(Bool,True{},False{},edges(True{})))

def reject_isolated(eq: Graph.Same(Nat,Bool,Nat,Bool,Graph.identity(Nat,Bool),changed_isolated())) -> Empty:
  match eq:
    case (vertices,edges):
      false_true(Equal.sym(Bool,True{},False{},Equal.cong(Nat,Bool,n => Nat.is_eq(n,2n),2n,3n,vertices(2n))))

def signature() -> Diagram.Signature<Unit,Vertices,Arrows,arity>:
  Diagram.Signature{p => (source_shape(),({==},source_valid()))}

def between() -> Diagram.Between(Unit,Vertices,Arrows,arity,Nat,Bool,Nat,Unit,source_object(),target_object()):
  collapse_hom()
