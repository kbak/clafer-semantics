import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph

# SoSyM §6.1.1–3/Figure 21c: exact identities, independently of display names.
# [impl->req~formalcd-metamodel-shape~1]
type Node is Data:
  Classifier{}
  Class{}
  Map{}
  Incl{}
  Predef{}
  Sing{}
  Dom{}
  StringClass{}
  PredefStr{}
  Formula{}
  Signature{}

type Edge is Data:
  PredefStrIn{}
  ClassIn{}
  MapIn{}
  PredefIn{}
  SingIn{}
  DomIn{}
  InclIn{}
  Name{}
  PredefName{}
  So{}
  Ta{}
  Args{}
  Pred{}

def source(e: Edge) -> Node:
  match e:
    case PredefStrIn{}: PredefStr{}
    case ClassIn{}: Class{}
    case MapIn{}: Map{}
    case PredefIn{}: Predef{}
    case SingIn{}: Sing{}
    case DomIn{}: Dom{}
    case InclIn{}: Incl{}
    case Name{}: Classifier{}
    case PredefName{}: Predef{}
    case So{}: Map{}
    case Ta{}: Map{}
    case Args{}: Formula{}
    case Pred{}: Formula{}

def target(e: Edge) -> Node:
  match e:
    case PredefStrIn{}: StringClass{}
    case ClassIn{}: Classifier{}
    case MapIn{}: Classifier{}
    case PredefIn{}: Class{}
    case SingIn{}: Predef{}
    case DomIn{}: Predef{}
    case InclIn{}: Map{}
    case Name{}: StringClass{}
    case PredefName{}: PredefStr{}
    case So{}: Class{}
    case Ta{}: Class{}
    case Args{}: Map{}
    case Pred{}: Signature{}

def shape() -> Graph.Shape<Node,Edge>:
  Graph.Shape{Fn.Code{source},Fn.Code{target}}

# [proof->req~formalcd-metamodel-shape~1]
def valid() -> Graph.ShapeValid(Node,Edge,shape()):
  (e => (source(e),{==}),e => (target(e),{==}))

# Accepted inferred name-discipline subgraph; no extra figure arrows.
type NameNode is Data:
  NClassifier{}
  NClass{}
  NMap{}
  NIncl{}
  NPredef{}
  NSing{}
  NDom{}
  NStringClass{}
  NPredefStr{}

type NameEdge is Data:
  NPredefStrIn{}
  NClassIn{}
  NMapIn{}
  NPredefIn{}
  NSingIn{}
  NDomIn{}
  NInclIn{}
  NName{}
  NPredefName{}

def name_source(e: NameEdge) -> NameNode:
  match e:
    case NPredefStrIn{}: NPredefStr{}
    case NClassIn{}: NClass{}
    case NMapIn{}: NMap{}
    case NPredefIn{}: NPredef{}
    case NSingIn{}: NSing{}
    case NDomIn{}: NDom{}
    case NInclIn{}: NIncl{}
    case NName{}: NClassifier{}
    case NPredefName{}: NPredef{}

def name_target(e: NameEdge) -> NameNode:
  match e:
    case NPredefStrIn{}: NStringClass{}
    case NClassIn{}: NClassifier{}
    case NMapIn{}: NClassifier{}
    case NPredefIn{}: NClass{}
    case NSingIn{}: NPredef{}
    case NDomIn{}: NPredef{}
    case NInclIn{}: NMap{}
    case NName{}: NStringClass{}
    case NPredefName{}: NPredefStr{}

def name_shape() -> Graph.Shape<NameNode,NameEdge>:
  Graph.Shape{Fn.Code{name_source},Fn.Code{name_target}}

def name_valid() -> Graph.ShapeValid(NameNode,NameEdge,name_shape()):
  (e => (name_source(e),{==}),e => (name_target(e),{==}))

def name_vertex(v: NameNode) -> Node:
  match v:
    case NClassifier{}: Classifier{}
    case NClass{}: Class{}
    case NMap{}: Map{}
    case NIncl{}: Incl{}
    case NPredef{}: Predef{}
    case NSing{}: Sing{}
    case NDom{}: Dom{}
    case NStringClass{}: StringClass{}
    case NPredefStr{}: PredefStr{}

def name_edge(e: NameEdge) -> Edge:
  match e:
    case NPredefStrIn{}: PredefStrIn{}
    case NClassIn{}: ClassIn{}
    case NMapIn{}: MapIn{}
    case NPredefIn{}: PredefIn{}
    case NSingIn{}: SingIn{}
    case NDomIn{}: DomIn{}
    case NInclIn{}: InclIn{}
    case NName{}: Name{}
    case NPredefName{}: PredefName{}

def name_binding() -> Graph.Code<NameNode,NameEdge,Node,Edge>:
  Graph.Code{Fn.Code{name_vertex},Fn.Code{name_edge}}

def name_source_law(+e: NameEdge) -> {source(name_edge(e)) == name_vertex(name_source(e)) : Node}:
  match e:
    case NPredefStrIn{}: {==}
    case NClassIn{}: {==}
    case NMapIn{}: {==}
    case NPredefIn{}: {==}
    case NSingIn{}: {==}
    case NDomIn{}: {==}
    case NInclIn{}: {==}
    case NName{}: {==}
    case NPredefName{}: {==}

def name_target_law(+e: NameEdge) -> {target(name_edge(e)) == name_vertex(name_target(e)) : Node}:
  match e:
    case NPredefStrIn{}: {==}
    case NClassIn{}: {==}
    case NMapIn{}: {==}
    case NPredefIn{}: {==}
    case NSingIn{}: {==}
    case NDomIn{}: {==}
    case NInclIn{}: {==}
    case NName{}: {==}
    case NPredefName{}: {==}

# [proof->req~formalcd-metamodel-shape~1]
def name_binding_valid() -> Graph.Valid(NameNode,NameEdge,Node,Edge,name_shape(),shape(),name_binding()):
  (v => (name_vertex(v),{==}),e => (name_edge(e),({==},(name_source_law(e),name_target_law(e)))))

# Accepted inferred arity-discipline subgraph; no extra figure arrows.
type ArityNode is Data:
  AFormula{}
  ASignature{}
  AMap{}
  AClass{}

type ArityEdge is Data:
  ASo{}
  ATa{}
  AArgs{}
  APred{}

def arity_source(e: ArityEdge) -> ArityNode:
  match e:
    case ASo{}: AMap{}
    case ATa{}: AMap{}
    case AArgs{}: AFormula{}
    case APred{}: AFormula{}

def arity_target(e: ArityEdge) -> ArityNode:
  match e:
    case ASo{}: AClass{}
    case ATa{}: AClass{}
    case AArgs{}: AMap{}
    case APred{}: ASignature{}

def arity_shape() -> Graph.Shape<ArityNode,ArityEdge>:
  Graph.Shape{Fn.Code{arity_source},Fn.Code{arity_target}}

def arity_valid() -> Graph.ShapeValid(ArityNode,ArityEdge,arity_shape()):
  (e => (arity_source(e),{==}),e => (arity_target(e),{==}))

def arity_vertex(v: ArityNode) -> Node:
  match v:
    case AFormula{}: Formula{}
    case ASignature{}: Signature{}
    case AMap{}: Map{}
    case AClass{}: Class{}

def arity_edge(e: ArityEdge) -> Edge:
  match e:
    case ASo{}: So{}
    case ATa{}: Ta{}
    case AArgs{}: Args{}
    case APred{}: Pred{}

def arity_binding() -> Graph.Code<ArityNode,ArityEdge,Node,Edge>:
  Graph.Code{Fn.Code{arity_vertex},Fn.Code{arity_edge}}

def arity_source_law(+e: ArityEdge) -> {source(arity_edge(e)) == arity_vertex(arity_source(e)) : Node}:
  match e:
    case ASo{}: {==}
    case ATa{}: {==}
    case AArgs{}: {==}
    case APred{}: {==}

def arity_target_law(+e: ArityEdge) -> {target(arity_edge(e)) == arity_vertex(arity_target(e)) : Node}:
  match e:
    case ASo{}: {==}
    case ATa{}: {==}
    case AArgs{}: {==}
    case APred{}: {==}

# [proof->req~formalcd-metamodel-shape~1]
def arity_binding_valid() -> Graph.Valid(ArityNode,ArityEdge,Node,Edge,arity_shape(),shape(),arity_binding()):
  (v => (arity_vertex(v),{==}),e => (arity_edge(e),({==},(arity_source_law(e),arity_target_law(e)))))

# SING, its modeled class and a singleton object are three different carriers.
type SingletonClass is Data:
  ModeledSing{}
type SingletonObject is Data:
  Star{}
def object_class(x: SingletonObject) -> SingletonClass:
  ModeledSing{}
# [proof->req~formalcd-metamodel-shape~1]
def star_has_sing_class() -> {object_class(Star{}) == ModeledSing{} : SingletonClass}:
  {==}
