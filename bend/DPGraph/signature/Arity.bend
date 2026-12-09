import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ./Index.bend as Index
import ./Vocabulary.bend as Vocabulary

# SoSyM Table 3/A.1 and B.4: these are total-edge presentations of typed arities.
# [impl->req~predicate-arities~1]
type Unary is Data:
  Source{}
  Target{}

type Opposite is Data:
  Left{}
  Right{}

type Triangle is Data:
  First{}
  Middle{}
  Last{}

type TriangleEdge is Data:
  FirstArrow{}
  SecondArrow{}
  DirectArrow{}

type Fan<-I: Data> is Data:
  Center{}
  Member{+index: I}

def unary_source(edge: Unit) -> Unary:
  Source{}

def unary_target(edge: Unit) -> Unary:
  Target{}

def opposite_source(edge: Bool) -> Opposite:
  match edge:
    case False{}:
      Left{}
    case True{}:
      Right{}

def opposite_target(edge: Bool) -> Opposite:
  match edge:
    case False{}:
      Right{}
    case True{}:
      Left{}

def triangle_source(edge: TriangleEdge) -> Triangle:
  match edge:
    case FirstArrow{}:
      First{}
    case SecondArrow{}:
      Middle{}
    case DirectArrow{}:
      First{}

def triangle_target(edge: TriangleEdge) -> Triangle:
  match edge:
    case FirstArrow{}:
      Middle{}
    case SecondArrow{}:
      Last{}
    case DirectArrow{}:
      Last{}

type Direction is Data:
  Outward{}
  Inward{}

# Section 6.1.2/Figure 21 and accepted Q8: cover and disjointness share a target.
def fan_in_direction() -> Direction:
  Inward{}

def directed_source(-n: Nat, direction: Direction, edge: Index.At(n)) -> Fan<Index.At(n)>:
  match direction:
    case Outward{}:
      Center{}
    case Inward{}:
      Member{edge}

def directed_target(-n: Nat, direction: Direction, edge: Index.At(n)) -> Fan<Index.At(n)>:
  match direction:
    case Outward{}:
      Member{edge}
    case Inward{}:
      Center{}

def fan_out_source(-n: Nat, edge: Index.At(n)) -> Fan<Index.At(n)>:
  directed_source(n,Outward{},edge)

def fan_out_target(-n: Nat, edge: Index.At(n)) -> Fan<Index.At(n)>:
  directed_target(n,Outward{},edge)

def fan_in_source(-n: Nat, edge: Index.At(n)) -> Fan<Index.At(n)>:
  directed_source(n,fan_in_direction(),edge)

def fan_in_target(-n: Nat, edge: Index.At(n)) -> Fan<Index.At(n)>:
  directed_target(n,fan_in_direction(),edge)

def unary() -> Graph.Shape<Unary,Unit>:
  Graph.Shape{Fn.Code{unary_source},Fn.Code{unary_target}}

def opposite() -> Graph.Shape<Opposite,Bool>:
  Graph.Shape{Fn.Code{opposite_source},Fn.Code{opposite_target}}

def triangle() -> Graph.Shape<Triangle,TriangleEdge>:
  Graph.Shape{Fn.Code{triangle_source},Fn.Code{triangle_target}}

def fan_out(-n: Nat) -> Graph.Shape<Fan<Index.At(n)>,Index.At(n)>:
  Graph.Shape{Fn.Code{fan_out_source(n)},Fn.Code{fan_out_target(n)}}

def fan_in(-n: Nat) -> Graph.Shape<Fan<Index.At(n)>,Index.At(n)>:
  Graph.Shape{Fn.Code{fan_in_source(n)},Fn.Code{fan_in_target(n)}}

# Every endpoint description has an actual total evaluator.
# [proof->req~dpgraph-core~1]
def unary_valid() -> Graph.ShapeValid(Unary,Unit,unary()):
  (edge => (unary_source(edge),{==}),edge => (unary_target(edge),{==}))

def opposite_valid() -> Graph.ShapeValid(Opposite,Bool,opposite()):
  (edge => (opposite_source(edge),{==}),edge => (opposite_target(edge),{==}))

def triangle_valid() -> Graph.ShapeValid(Triangle,TriangleEdge,triangle()):
  (edge => (triangle_source(edge),{==}),edge => (triangle_target(edge),{==}))

def fan_out_valid(-n: Nat) -> Graph.ShapeValid(Fan<Index.At(n)>,Index.At(n),fan_out(n)):
  (edge => (fan_out_source(n,edge),{==}),edge => (fan_out_target(n,edge),{==}))

def fan_in_valid(-n: Nat) -> Graph.ShapeValid(Fan<Index.At(n)>,Index.At(n),fan_in(n)):
  (edge => (fan_in_source(n,edge),{==}),edge => (fan_in_target(n,edge),{==}))

# The isolated center survives n=0; an arity is not just its argument edge list.
# [proof->req~predicate-arities~1]
def zero_vertex(+vertex: Fan<Index.At(0n)>) -> {vertex == Center{} : Fan<Index.At(0n)>}:
  match vertex:
    case Center{}:
      {==}
    case Member{index}:
      Index.absurd({Member{index} == Center{} : Fan<Index.At(0n)>},Index.empty(index))

# [impl->req~predicate-arities~1]
def vertices(symbol: Vocabulary.Symbol) -> Data:
  match symbol:
    case Vocabulary.Inverse{}:
      Opposite
    case Vocabulary.Commutation{}:
      Triangle
    case Vocabulary.KeyFamily{n}:
      Fan<Index.At(n)>
    case Vocabulary.Cover{n}:
      Fan<Index.At(n)>
    case Vocabulary.Disjoint{n}:
      Fan<Index.At(n)>
    case Vocabulary.SetValued{}:
      Unary
    case Vocabulary.Total{}:
      Unary
    case Vocabulary.SingleValued{}:
      Unary
    case Vocabulary.Inclusion{}:
      Unary
    case Vocabulary.TargetMultiplicity{range}:
      Unary
    case Vocabulary.SourceMultiplicity{range}:
      Unary

def edges(symbol: Vocabulary.Symbol) -> Data:
  match symbol:
    case Vocabulary.Inverse{}:
      Bool
    case Vocabulary.Commutation{}:
      TriangleEdge
    case Vocabulary.KeyFamily{n}:
      Index.At(n)
    case Vocabulary.Cover{n}:
      Index.At(n)
    case Vocabulary.Disjoint{n}:
      Index.At(n)
    case Vocabulary.SetValued{}:
      Unit
    case Vocabulary.Total{}:
      Unit
    case Vocabulary.SingleValued{}:
      Unit
    case Vocabulary.Inclusion{}:
      Unit
    case Vocabulary.TargetMultiplicity{range}:
      Unit
    case Vocabulary.SourceMultiplicity{range}:
      Unit

def shape(symbol: Vocabulary.Symbol) -> Graph.Shape<vertices(symbol),edges(symbol)>:
  match symbol:
    case Vocabulary.Inverse{}:
      opposite()
    case Vocabulary.Commutation{}:
      triangle()
    case Vocabulary.KeyFamily{n}:
      fan_out(n)
    case Vocabulary.Cover{n}:
      fan_in(n)
    case Vocabulary.Disjoint{n}:
      fan_in(n)
    case Vocabulary.SetValued{}:
      unary()
    case Vocabulary.Total{}:
      unary()
    case Vocabulary.SingleValued{}:
      unary()
    case Vocabulary.Inclusion{}:
      unary()
    case Vocabulary.TargetMultiplicity{range}:
      unary()
    case Vocabulary.SourceMultiplicity{range}:
      unary()

# [proof->req~predicate-arities~1]
# [proof->req~dpgraph-core~1]
def shape_valid(symbol: Vocabulary.Symbol) -> Graph.ShapeValid(vertices(symbol),edges(symbol),shape(symbol)):
  match symbol:
    case Vocabulary.Inverse{}:
      opposite_valid()
    case Vocabulary.Commutation{}:
      triangle_valid()
    case Vocabulary.KeyFamily{n}:
      fan_out_valid(n)
    case Vocabulary.Cover{n}:
      fan_in_valid(n)
    case Vocabulary.Disjoint{n}:
      fan_in_valid(n)
    case Vocabulary.SetValued{}:
      unary_valid()
    case Vocabulary.Total{}:
      unary_valid()
    case Vocabulary.SingleValued{}:
      unary_valid()
    case Vocabulary.Inclusion{}:
      unary_valid()
    case Vocabulary.TargetMultiplicity{range}:
      unary_valid()
    case Vocabulary.SourceMultiplicity{range}:
      unary_valid()

# [impl->req~predicate-arities~1]
def signature() -> Diagram.Signature<Vocabulary.Symbol,vertices,edges,shape>:
  Diagram.Signature{symbol => (shape(symbol),({==},shape_valid(symbol)))}
