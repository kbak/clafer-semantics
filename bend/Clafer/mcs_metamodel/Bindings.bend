import Base
import ./Shape.bend as Shape
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index

def partition_member(i: Index.At(2n)) -> Shape.Node:
  match i:
    case Index.ZeroIndex{}: Shape.ClassRole{}
    case Index.NextIndex{Index.ZeroIndex{}}: Shape.MapRole{}
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd(Shape.Node,empty)

def partition_vertex(v: Arity.Fan<Index.At(2n)>) -> Shape.Node:
  match v:
    case Arity.Center{}: Shape.Role{}
    case Arity.Member{i}: partition_member(i)

def partition_edge(i: Index.At(2n)) -> Shape.Edge:
  match i:
    case Index.ZeroIndex{}: Shape.ClassIn{}
    case Index.NextIndex{Index.ZeroIndex{}}: Shape.MapIn{}
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd(Shape.Edge,empty)

# SoSyM Figure 23: ClassRole/MapRole partition Role, with inward arrows.
# [impl->req~clafer-mcs-metamodel~1]
def partition() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge>:
  Graph.Code{Fn.Code{partition_vertex},Fn.Code{partition_edge}}

def partition_at(+i: Index.At(2n)) -> Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_in(2n),Shape.shape(),partition(),i):
  match i:
    case Index.ZeroIndex{}: (Shape.ClassIn{},({==},({==},{==})))
    case Index.NextIndex{Index.ZeroIndex{}}: (Shape.MapIn{},({==},({==},{==})))
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd(Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_in(2n),Shape.shape(),partition(),Index.NextIndex{Index.NextIndex{empty}}),empty)

# [proof->req~clafer-mcs-metamodel~1]
def partition_valid() -> Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_in(2n),Shape.shape(),partition()):
  (v => (partition_vertex(v),{==}),partition_at)

def key_member(i: Index.At(2n)) -> Shape.Node:
  match i:
    case Index.ZeroIndex{}: Shape.MapRole{}
    case Index.NextIndex{Index.ZeroIndex{}}: Shape.Signature{}
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd(Shape.Node,empty)

def key_vertex(v: Arity.Fan<Index.At(2n)>) -> Shape.Node:
  match v:
    case Arity.Center{}: Shape.Formula{}
    case Arity.Member{i}: key_member(i)

def key_edge(i: Index.At(2n)) -> Shape.Edge:
  match i:
    case Index.ZeroIndex{}: Shape.Args{}
    case Index.NextIndex{Index.ZeroIndex{}}: Shape.Pred{}
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd(Shape.Edge,empty)

# [impl->req~clafer-mcs-metamodel~1]
def key() -> Graph.Code<Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge>:
  Graph.Code{Fn.Code{key_vertex},Fn.Code{key_edge}}

def key_at(+i: Index.At(2n)) -> Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_out(2n),Shape.shape(),key(),i):
  match i:
    case Index.ZeroIndex{}: (Shape.Args{},({==},({==},{==})))
    case Index.NextIndex{Index.ZeroIndex{}}: (Shape.Pred{},({==},({==},{==})))
    case Index.NextIndex{Index.NextIndex{empty}}: Index.absurd(Graph.EdgeAt(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_out(2n),Shape.shape(),key(),Index.NextIndex{Index.NextIndex{empty}}),empty)

# [proof->req~clafer-mcs-metamodel~1]
def key_valid() -> Graph.Valid(Arity.Fan<Index.At(2n)>,Index.At(2n),Shape.Node,Shape.Edge,Arity.fan_out(2n),Shape.shape(),key()):
  (v => (key_vertex(v),{==}),key_at)
