import Base
import ./Shape.bend as Shape
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index

def classifiers_member(i: Index.At(2n)) -> Shape.Node:
  match i:
    case Index.ZeroIndex{}: Shape.Class{}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: Shape.Map{}
        case Index.NextIndex{k}: Index.absurd(Shape.Node,Index.empty(k))

def classifiers_edge(i: Index.At(2n)) -> Shape.Edge:
  match i:
    case Index.ZeroIndex{}: Shape.ClassIn{}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: Shape.MapIn{}
        case Index.NextIndex{k}: Index.absurd(Shape.Edge,Index.empty(k))

def classifiers_vertex(x: Arity.Fan<Index.At(2n)>) -> Shape.Node:
  match x:
    case Arity.Center{}: Shape.Classifier{}
    case Arity.Member{i}: classifiers_member(i)

# [impl->req~formalcd-metamodel-shape~1]
def classifiers() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge>:
  Graph.Code{Fn.Code{classifiers_vertex},Fn.Code{classifiers_edge}}

def classifiers_source(+i: Index.At(2n)) -> {Shape.source(classifiers_edge(i)) == classifiers_vertex(Arity.fan_in_source(2n,i)) : Shape.Node}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({Shape.source(classifiers_edge(i)) == classifiers_vertex(Arity.fan_in_source(2n,i)) : Shape.Node},Index.empty(k))

def classifiers_target(+i: Index.At(2n)) -> {Shape.target(classifiers_edge(i)) == classifiers_vertex(Arity.fan_in_target(2n,i)) : Shape.Node}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({Shape.target(classifiers_edge(i)) == classifiers_vertex(Arity.fan_in_target(2n,i)) : Shape.Node},Index.empty(k))

# [proof->req~formalcd-metamodel-shape~1]
def classifiers_valid() -> Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_in(2n),Shape.shape(),classifiers()):
  (v => (classifiers_vertex(v),{==}),e => (classifiers_edge(e),({==},(classifiers_source(e),classifiers_target(e)))))

def predefined_member(i: Index.At(2n)) -> Shape.Node:
  match i:
    case Index.ZeroIndex{}: Shape.Sing{}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: Shape.Dom{}
        case Index.NextIndex{k}: Index.absurd(Shape.Node,Index.empty(k))

def predefined_edge(i: Index.At(2n)) -> Shape.Edge:
  match i:
    case Index.ZeroIndex{}: Shape.SingIn{}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: Shape.DomIn{}
        case Index.NextIndex{k}: Index.absurd(Shape.Edge,Index.empty(k))

def predefined_vertex(x: Arity.Fan<Index.At(2n)>) -> Shape.Node:
  match x:
    case Arity.Center{}: Shape.Predef{}
    case Arity.Member{i}: predefined_member(i)

# [impl->req~formalcd-metamodel-shape~1]
def predefined() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge>:
  Graph.Code{Fn.Code{predefined_vertex},Fn.Code{predefined_edge}}

def predefined_source(+i: Index.At(2n)) -> {Shape.source(predefined_edge(i)) == predefined_vertex(Arity.fan_in_source(2n,i)) : Shape.Node}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({Shape.source(predefined_edge(i)) == predefined_vertex(Arity.fan_in_source(2n,i)) : Shape.Node},Index.empty(k))

def predefined_target(+i: Index.At(2n)) -> {Shape.target(predefined_edge(i)) == predefined_vertex(Arity.fan_in_target(2n,i)) : Shape.Node}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({Shape.target(predefined_edge(i)) == predefined_vertex(Arity.fan_in_target(2n,i)) : Shape.Node},Index.empty(k))

# [proof->req~formalcd-metamodel-shape~1]
def predefined_valid() -> Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_in(2n),Shape.shape(),predefined()):
  (v => (predefined_vertex(v),{==}),e => (predefined_edge(e),({==},(predefined_source(e),predefined_target(e)))))

def key_member(i: Index.At(2n)) -> Shape.Node:
  match i:
    case Index.ZeroIndex{}: Shape.Map{}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: Shape.Signature{}
        case Index.NextIndex{k}: Index.absurd(Shape.Node,Index.empty(k))

def key_edge(i: Index.At(2n)) -> Shape.Edge:
  match i:
    case Index.ZeroIndex{}: Shape.Args{}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: Shape.Pred{}
        case Index.NextIndex{k}: Index.absurd(Shape.Edge,Index.empty(k))

def key_vertex(x: Arity.Fan<Index.At(2n)>) -> Shape.Node:
  match x:
    case Arity.Center{}: Shape.Formula{}
    case Arity.Member{i}: key_member(i)

# [impl->req~formalcd-metamodel-shape~1]
def key() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge>:
  Graph.Code{Fn.Code{key_vertex},Fn.Code{key_edge}}

def key_source(+i: Index.At(2n)) -> {Shape.source(key_edge(i)) == key_vertex(Arity.fan_out_source(2n,i)) : Shape.Node}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({Shape.source(key_edge(i)) == key_vertex(Arity.fan_out_source(2n,i)) : Shape.Node},Index.empty(k))

def key_target(+i: Index.At(2n)) -> {Shape.target(key_edge(i)) == key_vertex(Arity.fan_out_target(2n,i)) : Shape.Node}:
  match i:
    case Index.ZeroIndex{}: {==}
    case Index.NextIndex{j}:
      match j:
        case Index.ZeroIndex{}: {==}
        case Index.NextIndex{k}: Index.absurd({Shape.target(key_edge(i)) == key_vertex(Arity.fan_out_target(2n,i)) : Shape.Node},Index.empty(k))

# [proof->req~formalcd-metamodel-shape~1]
def key_valid() -> Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_out(2n),Shape.shape(),key()):
  (v => (key_vertex(v),{==}),e => (key_edge(e),({==},(key_source(e),key_target(e)))))

