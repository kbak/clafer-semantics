import Base
import ./Function.bend as Fn
import ./Graph.bend as Graph
import ./Diagram.bend as Diagram

type Vertex is Data:
  Start{}
  Finish{}
  Isolated{}

def Vertices(p: Unit) -> Data:
  Vertex

def Arrows(p: Unit) -> Data:
  Bool

def source_shape() -> Graph.Shape<Vertex,Bool>:
  Graph.Shape{Fn.Code{x => Start{}},Fn.Code{x => Finish{}}}

def target_shape() -> Graph.Shape<Vertex,Bool>:
  Graph.Shape{Fn.Code{x => Start{}},Fn.Code{x => Finish{}}}

def arity(p: Unit) -> Graph.Shape<Vertex,Bool>:
  source_shape()

def source_valid() -> Graph.ShapeValid(Vertex,Bool,source_shape()):
  (x => (Start{},{==}), x => (Finish{},{==}))

def target_valid() -> Graph.ShapeValid(Vertex,Bool,target_shape()):
  (x => (Start{},{==}), x => (Finish{},{==}))

def collapse() -> Graph.Code<Vertex,Bool,Vertex,Bool>:
  Graph.Code{Fn.Code{x => x},Fn.Code{x => False{}}}

def collapse_valid() -> Graph.Valid(Vertex,Bool,Vertex,Bool,source_shape(),target_shape(),collapse()):
  (x => (x,{==}),x => (False{},({==},({==},{==}))))

def Source(p: Unit, b: Graph.Code<Vertex,Bool,Vertex,Bool>) -> Type:
  Graph.Same(Vertex,Bool,Vertex,Bool,b,Graph.identity(Vertex,Bool))

def Target(p: Unit, b: Graph.Code<Vertex,Bool,Vertex,Bool>) -> Type:
  Graph.Same(Vertex,Bool,Vertex,Bool,b,collapse())

def source_ext(+p: Unit, +b: Graph.Code<Vertex,Bool,Vertex,Bool>, +c: Graph.Code<Vertex,Bool,Vertex,Bool>,
               eq: Graph.Same(Vertex,Bool,Vertex,Bool,b,c), mem: Source(p,b)) -> Source(p,c):
  Graph.trans(Vertex,Bool,Vertex,Bool,c,b,Graph.identity(Vertex,Bool),Graph.sym(Vertex,Bool,Vertex,Bool,b,c,eq),mem)

def target_ext(+p: Unit, +b: Graph.Code<Vertex,Bool,Vertex,Bool>, +c: Graph.Code<Vertex,Bool,Vertex,Bool>,
               eq: Graph.Same(Vertex,Bool,Vertex,Bool,b,c), mem: Target(p,b)) -> Target(p,c):
  Graph.trans(Vertex,Bool,Vertex,Bool,c,b,collapse(),Graph.sym(Vertex,Bool,Vertex,Bool,b,c,eq),mem)

def source_object() -> Diagram.Object<Unit,Vertices,Arrows,Vertex,Bool>:
  Diagram.Object{source_shape(),source_valid(),Source,p => b => c => eq => mem => source_ext(p,b,c,eq,mem)}

def target_object() -> Diagram.Object<Unit,Vertices,Arrows,Vertex,Bool>:
  Diagram.Object{target_shape(),target_valid(),Target,p => b => c => eq => mem => target_ext(p,b,c,eq,mem)}

def source_declaration() -> Diagram.Declared(Unit,Vertices,Arrows,arity,Vertex,Bool,source_shape(),Source,Unit{},Graph.identity(Vertex,Bool)):
  (Graph.valid_identity(Vertex,Bool,source_shape()),Graph.refl(Vertex,Bool,Vertex,Bool,Graph.identity(Vertex,Bool)))

def collapse_preserves(+p: Unit, +b: Graph.Code<Vertex,Bool,Vertex,Bool>,
                       dec: Diagram.Declared(Unit,Vertices,Arrows,arity,Vertex,Bool,source_shape(),Source,p,b)) ->
    Diagram.Declared(Unit,Vertices,Arrows,arity,Vertex,Bool,target_shape(),Target,p,Graph.compose(Vertex,Bool,Vertex,Bool,Vertex,Bool,b,collapse())):
  match b:
    case Graph.Code{Fn.Code{bv},Fn.Code{be}}:
      match dec:
        case (valid,mem):
          (Graph.valid_compose(Vertex,Bool,Vertex,Bool,Vertex,Bool,source_shape(),source_shape(),target_shape(),b,collapse(),valid,collapse_valid()),
           Graph.post_cong(Vertex,Bool,Vertex,Bool,Vertex,Bool,b,Graph.identity(Vertex,Bool),collapse(),mem))

# [impl->req~dpgraph-examples~1]
def collapse_hom() -> Diagram.Hom<Unit,Vertices,Arrows,arity,Vertex,Bool,Vertex,Bool,source_shape(),target_shape(),Source,Target>:
  Diagram.Hom{collapse(),collapse_valid(),p => b => dec => collapse_preserves(p,b,dec)}

def swap() -> Graph.Code<Vertex,Bool,Vertex,Bool>:
  Graph.Code{Fn.Code{x => x},Fn.Code{Bool.not}}

def swap_valid() -> Graph.Valid(Vertex,Bool,Vertex,Bool,target_shape(),target_shape(),swap()):
  (x => (x,{==}),x => (Bool.not(x),({==},({==},{==}))))

def Final(p: Unit, b: Graph.Code<Vertex,Bool,Vertex,Bool>) -> Type:
  Graph.Same(Vertex,Bool,Vertex,Bool,b,Graph.compose(Vertex,Bool,Vertex,Bool,Vertex,Bool,collapse(),swap()))

def swap_preserves(+p: Unit, +b: Graph.Code<Vertex,Bool,Vertex,Bool>,
                   dec: Diagram.Declared(Unit,Vertices,Arrows,arity,Vertex,Bool,target_shape(),Target,p,b)) ->
    Diagram.Declared(Unit,Vertices,Arrows,arity,Vertex,Bool,target_shape(),Final,p,Graph.compose(Vertex,Bool,Vertex,Bool,Vertex,Bool,b,swap())):
  match dec:
    case (valid,mem):
      (Graph.valid_compose(Vertex,Bool,Vertex,Bool,Vertex,Bool,source_shape(),target_shape(),target_shape(),b,swap(),valid,swap_valid()),
       Graph.post_cong(Vertex,Bool,Vertex,Bool,Vertex,Bool,b,collapse(),swap(),mem))

def swap_hom() -> Diagram.Hom<Unit,Vertices,Arrows,arity,Vertex,Bool,Vertex,Bool,target_shape(),target_shape(),Target,Final>:
  Diagram.Hom{swap(),swap_valid(),p => b => dec => swap_preserves(p,b,dec)}

def composed_hom() -> Diagram.Hom<Unit,Vertices,Arrows,arity,Vertex,Bool,Vertex,Bool,source_shape(),target_shape(),Source,Final>:
  Diagram.compose(Unit,Vertices,Arrows,arity,Vertex,Bool,Vertex,Bool,Vertex,Bool,source_shape(),target_shape(),target_shape(),Source,Target,Final,collapse_hom(),swap_hom())

def vertex_read(+x: Vertex, r: Graph.Valid(Vertex,Bool,Vertex,Bool,source_shape(),target_shape(),collapse())) -> Vertex:
  match r:
    case (v,e):
      Fn.observe(Vertex,Vertex,Fn.Code{n => n},x,v)

def edge_read(+code: Graph.Code<Vertex,Bool,Vertex,Bool>, +x: Bool,
              r: Graph.Realizes(Vertex,Bool,Vertex,Bool,code)) -> Bool:
  match code:
    case Graph.Code{vc,ec}:
      match r:
        case (v,e):
          Fn.observe(Bool,Bool,ec,x,e)

def collapse_edge(+x: Bool) -> Bool:
  edge_read(collapse(),x,Graph.realizes(Vertex,Bool,Vertex,Bool,source_shape(),target_shape(),collapse(),collapse_valid()))

def composed_edge(+x: Bool) -> Bool:
  edge_read(Graph.compose(Vertex,Bool,Vertex,Bool,Vertex,Bool,collapse(),swap()),x,
    Graph.realizes(Vertex,Bool,Vertex,Bool,source_shape(),target_shape(),Graph.compose(Vertex,Bool,Vertex,Bool,Vertex,Bool,collapse(),swap()),
      Graph.valid_compose(Vertex,Bool,Vertex,Bool,Vertex,Bool,source_shape(),target_shape(),target_shape(),collapse(),swap(),collapse_valid(),swap_valid())))

def vertex_tag(x: Vertex) -> Nat:
  match x:
    case Start{}:
      0n
    case Finish{}:
      1n
    case Isolated{}:
      2n

def bool_tag(x: Bool) -> Nat:
  match x:
    case False{}:
      0n
    case True{}:
      1n

def main() -> List<&2,Nat>:
  [vertex_tag(vertex_read(Start{},collapse_valid())),vertex_tag(vertex_read(Finish{},collapse_valid())),
   vertex_tag(vertex_read(Isolated{},collapse_valid())),bool_tag(collapse_edge(False{})),bool_tag(collapse_edge(True{})),
   bool_tag(composed_edge(False{})),bool_tag(composed_edge(True{}))]

def Missing(p: Unit, b: Graph.Code<Vertex,Bool,Vertex,Bool>) -> Type:
  Empty

def missing_result(-p: Unit, -b: Graph.Code<Vertex,Bool,Vertex,Bool>,
                   dec: Diagram.Declared(Unit,Vertices,Arrows,arity,Vertex,Bool,target_shape(),Missing,p,b)) -> Empty:
  match dec:
    case (valid,missing):
      missing

def no_missing(f: Diagram.Hom<Unit,Vertices,Arrows,arity,Vertex,Bool,Vertex,Bool,source_shape(),target_shape(),Source,Missing>) -> Empty:
  match f:
    case Diagram.Hom{code,valid,preserves}:
      missing_result(Unit{},Graph.compose(Vertex,Bool,Vertex,Bool,Vertex,Bool,Graph.identity(Vertex,Bool),code),
        preserves(Unit{},Graph.identity(Vertex,Bool),source_declaration()))
