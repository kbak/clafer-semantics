import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# SoSyM §6.2.3/Figure 23. Role and arrow identities are independent of names.
# [impl->req~clafer-mcs-metamodel~1]
type Node is Data:
  Clafer{}
  Role{}
  ClassRole{}
  MapRole{}
  InclRole{}
  StringClass{}
  PredefStr{}
  Formula{}
  Signature{}

type Edge is Data:
  ClassIn{}
  MapIn{}
  InclIn{}
  PredefStrIn{}
  Label{}
  So{}
  Ta{}
  Args{}
  Pred{}
  HeadClass{}
  SourceClass{}
  TargetClass{}
  HeadMap{}
  ParentMap{}
  DrefMap{}
  TargetMap{}
  SuperS{}
  SuperH{}
  SuperT{}
  Formulas{}

def source(edge: Edge) -> Node:
  match edge:
    case ClassIn{}: ClassRole{}
    case MapIn{}: MapRole{}
    case InclIn{}: InclRole{}
    case PredefStrIn{}: PredefStr{}
    case Label{}: Role{}
    case So{}: MapRole{}
    case Ta{}: MapRole{}
    case Args{}: Formula{}
    case Pred{}: Formula{}
    case HeadClass{}: Clafer{}
    case SourceClass{}: Clafer{}
    case TargetClass{}: Clafer{}
    case HeadMap{}: Clafer{}
    case ParentMap{}: Clafer{}
    case DrefMap{}: Clafer{}
    case TargetMap{}: Clafer{}
    case SuperS{}: Clafer{}
    case SuperH{}: Clafer{}
    case SuperT{}: Clafer{}
    case Formulas{}: Clafer{}

def target(edge: Edge) -> Node:
  match edge:
    case ClassIn{}: Role{}
    case MapIn{}: Role{}
    case InclIn{}: MapRole{}
    case PredefStrIn{}: StringClass{}
    case Label{}: StringClass{}
    case So{}: ClassRole{}
    case Ta{}: ClassRole{}
    case Args{}: MapRole{}
    case Pred{}: Signature{}
    case HeadClass{}: ClassRole{}
    case SourceClass{}: ClassRole{}
    case TargetClass{}: ClassRole{}
    case HeadMap{}: MapRole{}
    case ParentMap{}: MapRole{}
    case DrefMap{}: MapRole{}
    case TargetMap{}: MapRole{}
    case SuperS{}: InclRole{}
    case SuperH{}: InclRole{}
    case SuperT{}: InclRole{}
    case Formulas{}: Formula{}

def shape() -> Graph.Shape<Node,Edge>:
  Graph.Shape{Fn.Code{source},Fn.Code{target}}

# [proof->req~clafer-mcs-metamodel~1]
def valid() -> Graph.ShapeValid(Node,Edge,shape()):
  (e => (source(e),{==}),e => (target(e),{==}))
