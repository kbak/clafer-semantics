import Base
import ../vc/Graph.bend as Shape
import ../vc/Shape.bend as VC
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index

def inclusions_member(i: Index.At(2n)) -> VC.Node:
  match i:
    case Index.ZeroIndex{}: VC.ECU{}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: VC.Display{}
        case Index.NextIndex{k}: Index.absurd(VC.Node,Index.empty(k))

def inclusions_edge(i: Index.At(2n)) -> Shape.Edge:
  match i:
    case Index.ZeroIndex{}: Shape.I1{}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: Shape.I2{}
        case Index.NextIndex{k}: Index.absurd(Shape.Edge,Index.empty(k))

def inclusions_vertex(x: Arity.Fan<Index.At(2n)>) -> VC.Node:
  match x:
    case Arity.Center{}: VC.Comp{}
    case Arity.Member{i}: inclusions_member(i)

# [impl->req~formalcd-figure21-example~1]
def inclusions() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),VC.Node,Shape.Edge>:
  Graph.Code{Fn.Code{inclusions_vertex},Fn.Code{inclusions_edge}}

def inclusions_source(+i: Index.At(2n)) -> {Shape.source(inclusions_edge(i)) == inclusions_vertex(Arity.fan_in_source(2n,i)) : VC.Node}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({Shape.source(inclusions_edge(i)) == inclusions_vertex(Arity.fan_in_source(2n,i)) : VC.Node},Index.empty(k))

def inclusions_target(+i: Index.At(2n)) -> {Shape.target(inclusions_edge(i)) == inclusions_vertex(Arity.fan_in_target(2n,i)) : VC.Node}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({Shape.target(inclusions_edge(i)) == inclusions_vertex(Arity.fan_in_target(2n,i)) : VC.Node},Index.empty(k))

# [proof->req~formalcd-figure21-example~1]
def inclusions_valid() -> Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),VC.Node,Shape.Edge,Arity.fan_in(2n),Shape.shape(),inclusions()):
  (v => (inclusions_vertex(v),{==}),e => (inclusions_edge(e),({==},(inclusions_source(e),inclusions_target(e)))))

def opposite_vertex(x: Arity.Opposite) -> VC.Node:
  match x:
    case Arity.Left{}: VC.Display{}
    case Arity.Right{}: VC.ECU{}

def opposite_edge(e: Bool) -> Shape.Edge:
  match e:
    case False{}: Shape.Server{}
    case True{}: Shape.Display{}

def opposite() -> Graph.Code<Arity.Opposite,Bool,VC.Node,Shape.Edge>:
  Graph.Code{Fn.Code{opposite_vertex},Fn.Code{opposite_edge}}

def opposite_source(+e: Bool) -> {Shape.source(opposite_edge(e)) == opposite_vertex(Arity.opposite_source(e)) : VC.Node}:
  match e:
    case False{}: {==}
    case True{}: {==}

def opposite_target(+e: Bool) -> {Shape.target(opposite_edge(e)) == opposite_vertex(Arity.opposite_target(e)) : VC.Node}:
  match e:
    case False{}: {==}
    case True{}: {==}

# [proof->req~formalcd-figure21-example~1]
def opposite_valid() -> Graph.Valid(Arity.Opposite,Bool,VC.Node,Shape.Edge,Arity.opposite(),Shape.shape(),opposite()):
  (v => (opposite_vertex(v),{==}),e => (opposite_edge(e),({==},(opposite_source(e),opposite_target(e)))))
