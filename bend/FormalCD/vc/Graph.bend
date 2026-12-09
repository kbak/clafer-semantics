import Base
import ./Shape.bend as VC
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# Figure 21b carrier: the display inverse is outside VC's four-arrow arity.
# [impl->req~formalcd-vc-semantics~1]
type Edge is Data:
  I1{}
  I2{}
  Server{}
  Display{}
  Version{}

def source(e: Edge) -> VC.Node:
  match e:
    case I1{}: VC.ECU{}
    case I2{}: VC.Display{}
    case Server{}: VC.Display{}
    case Display{}: VC.ECU{}
    case Version{}: VC.Comp{}

def target(e: Edge) -> VC.Node:
  match e:
    case I1{}: VC.Comp{}
    case I2{}: VC.Comp{}
    case Server{}: VC.ECU{}
    case Display{}: VC.Display{}
    case Version{}: VC.Int{}

def shape() -> Graph.Shape<VC.Node,Edge>:
  Graph.Shape{Fn.Code{source},Fn.Code{target}}

def valid() -> Graph.ShapeValid(VC.Node,Edge,shape()):
  (e => (source(e),{==}),e => (target(e),{==}))

def binding_edge(e: VC.Edge) -> Edge:
  match e:
    case VC.Server{}: Server{}
    case VC.I1{}: I1{}
    case VC.I2{}: I2{}
    case VC.Version{}: Version{}

# [impl->req~formalcd-vc-semantics~1]
def binding() -> Graph.Code<VC.Node,VC.Edge,VC.Node,Edge>:
  Graph.Code{Fn.identity(VC.Node),Fn.Code{binding_edge}}

def source_law(+e: VC.Edge) -> {source(binding_edge(e)) == VC.source(e) : VC.Node}:
  match e:
    case VC.Server{}: {==}
    case VC.I1{}: {==}
    case VC.I2{}: {==}
    case VC.Version{}: {==}

def target_law(+e: VC.Edge) -> {target(binding_edge(e)) == VC.target(e) : VC.Node}:
  match e:
    case VC.Server{}: {==}
    case VC.I1{}: {==}
    case VC.I2{}: {==}
    case VC.Version{}: {==}

# [proof->req~formalcd-vc-semantics~1]
def binding_valid() -> Graph.Valid(VC.Node,VC.Edge,VC.Node,Edge,VC.shape(),shape(),binding()):
  (Fn.realize_identity(VC.Node),e => (binding_edge(e),({==},(source_law(e),target_law(e)))))
