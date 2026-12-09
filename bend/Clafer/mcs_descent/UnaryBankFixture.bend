import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag

type Tag is Data:
  SetTag{}
  InclusionTag{}
  TotalTag{}

# Each declaration retains the whole unary binding, not just an edge label.
# [impl->req~clafer-gluing-examples~1]
def formula(-V: Data,-E: Data,+shape: Graph.Shape<V,E>,+tag: Tag,+edge: E) -> Formula.Code<Symbol.Symbol,Arity.vertices,Arity.edges,V,E>:
  match tag:
    case SetTag{}: Formula.Formula{Symbol.SetValued{},Arrow.set_valued(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,V,E,Builtins.code(),shape,edge)}
    case InclusionTag{}: Formula.Formula{Symbol.Inclusion{},Arrow.inclusion(Symbol.Symbol,Arity.vertices,Arity.edges,Builtins.include,V,E,Builtins.code(),shape,edge)}
    case TotalTag{}: Formula.Formula{Symbol.Total{},Arrow.binding(V,E,shape,edge)}

# [proof->req~clafer-gluing-examples~1]
def valid(-V: Data,-E: Data,+shape: Graph.Shape<V,E>,+tag: Tag,+edge: E,live: Graph.ShapeValid(V,E,shape)) -> Formula.Valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,V,E,shape,formula(V,E,shape,tag,edge)):
  match tag:
    case SetTag{}: Arrow.set_valued_valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,V,E,Builtins.code(),shape,edge,Builtins.at(Symbol.SetValued{}),live)
    case InclusionTag{}: Arrow.inclusion_valid(Symbol.Symbol,Arity.vertices,Arity.edges,Arity.shape,Builtins.include,V,E,Builtins.code(),shape,edge,Builtins.at(Symbol.Inclusion{}),live)
    case TotalTag{}: Arrow.valid(V,E,shape,edge,live)

def first(-V: Data,-E: Data,+shape: Graph.Shape<V,E>,+tag: Tag,+edge: E) -> Arguments.Args(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,formula(V,E,shape,tag,edge)):
  match tag:
    case SetTag{}: Box.Box{Unit{}}
    case InclusionTag{}: Box.Box{Unit{}}
    case TotalTag{}: Box.Box{Unit{}}

def reflected(-E: Data,-i: E,-j: E,+relation: Relation.Code<Box.Box<Unit>,Box.Box<Unit>>,
    preserves: Bag.Preserves(Box.Box<Unit>,Box.Box<Unit>,E,Fn.Code{x => i},Fn.Code{x => j},relation),
    result: &y: Box.Box<Unit> -> Relation.Core(Box.Box<Unit>,Box.Box<Unit>,relation,Box.Box{Unit{}},y)) -> {i == j : E}:
  match result:
    case (y,related): Equal.sym(E,j,i,preserves(Box.Box{Unit{}},y,related))

def constant_key(-E: Data,-i: E,-j: E,bag: Bag.Bijection<Box.Box<Unit>,Box.Box<Unit>,E,Fn.Code{x => i},Fn.Code{x => j}>) -> {i == j : E}:
  match bag:
    case Bag.Bijection{relation,forth,back,out,into,preserves}: reflected(E,i,j,relation,preserves,forth(Box.Box{Unit{}}))

# Equality of unary argument bags retains the original actual map identity.
# [proof->req~clafer-gluing-examples~1]
def key(-V: Data,-E: Data,+shape: Graph.Shape<V,E>,+a: Tag,+b: Tag,+i: E,+j: E,
    bag: Arguments.SameBag(Symbol.Symbol,Arity.vertices,Arity.edges,V,E,formula(V,E,shape,a,i),formula(V,E,shape,b,j))) -> {i == j : E}:
  match shape:
    case Graph.Shape{Fn.Code{s},Fn.Code{t}}:
      match a b:
        case SetTag{} SetTag{}: constant_key(E,i,j,bag)
        case SetTag{} InclusionTag{}: constant_key(E,i,j,bag)
        case SetTag{} TotalTag{}: constant_key(E,i,j,bag)
        case InclusionTag{} SetTag{}: constant_key(E,i,j,bag)
        case InclusionTag{} InclusionTag{}: constant_key(E,i,j,bag)
        case InclusionTag{} TotalTag{}: constant_key(E,i,j,bag)
        case TotalTag{} SetTag{}: constant_key(E,i,j,bag)
        case TotalTag{} InclusionTag{}: constant_key(E,i,j,bag)
        case TotalTag{} TotalTag{}: constant_key(E,i,j,bag)
