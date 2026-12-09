import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Fixture.bend as Logic
import ./Index.bend as Index
import ./Vocabulary.bend as Vocabulary
import ./Arity.bend as Arity

# SoSyM B.4 full bindings retain vertex and edge actions, including isolated
# vertices and repeated arguments. Endpoints here follow the actual arity;
# independent laws fix its intended common-target orientation.
def V2() -> Data:
  Arity.Fan<Index.At(2n)>

def first() -> Index.At(2n):
  Index.zero(1n)

def second() -> Index.At(2n):
  Index.next(1n,Index.zero(0n))

def bound_vertex(v: V2()) -> Nat:
  match v:
    case Arity.Center{}:
      2n
    case Arity.Member{i}:
      Index.value(2n,i)

def bound_source(i: Index.At(2n)) -> Nat:
  bound_vertex(Arity.fan_in_source(2n,i))

def bound_target(i: Index.At(2n)) -> Nat:
  bound_vertex(Arity.fan_in_target(2n,i))

def bound_graph() -> Graph.Shape<Nat,Index.At(2n)>:
  Graph.Shape{Fn.Code{bound_source},Fn.Code{bound_target}}

def bound_graph_valid() -> Graph.ShapeValid(Nat,Index.At(2n),bound_graph()):
  (i => (bound_source(i),{==}),i => (bound_target(i),{==}))

def bound_map() -> Graph.Code<V2(),Index.At(2n),Nat,Index.At(2n)>:
  Graph.Code{Fn.Code{bound_vertex},Fn.identity(Index.At(2n))}

# [proof->req~predicate-arities~1]
def bound_valid() -> Graph.Valid(V2(),Index.At(2n),Nat,Index.At(2n),Arity.fan_in(2n),bound_graph(),bound_map()):
  (v => (bound_vertex(v),{==}),i => (i,({==},({==},{==}))))

def bound_binding() -> Graph.CertifiedMap<V2(),Index.At(2n),Nat,Index.At(2n),Arity.fan_in(2n),bound_graph()>:
  Graph.Mapping{bound_map(),bound_valid()}

def cover_binding() -> Graph.CertifiedMap<Arity.vertices(Vocabulary.Cover{2n}),Arity.edges(Vocabulary.Cover{2n}),Nat,Index.At(2n),Arity.shape(Vocabulary.Cover{2n}),bound_graph()>:
  bound_binding()

def disjoint_binding() -> Graph.CertifiedMap<Arity.vertices(Vocabulary.Disjoint{2n}),Arity.edges(Vocabulary.Disjoint{2n}),Nat,Index.At(2n),Arity.shape(Vocabulary.Disjoint{2n}),bound_graph()>:
  bound_binding()

def repeated_vertex(v: V2()) -> Bool:
  match v:
    case Arity.Center{}:
      True{}
    case Arity.Member{i}:
      False{}

def repeated_source(edge: Unit) -> Bool:
  repeated_vertex(Arity.fan_in_source(2n,first()))

def repeated_target(edge: Unit) -> Bool:
  repeated_vertex(Arity.fan_in_target(2n,first()))

def repeated_graph() -> Graph.Shape<Bool,Unit>:
  Graph.Shape{Fn.Code{repeated_source},Fn.Code{repeated_target}}

def repeated_graph_valid() -> Graph.ShapeValid(Bool,Unit,repeated_graph()):
  (edge => (repeated_source(edge),{==}),edge => (repeated_target(edge),{==}))

def repeated_map() -> Graph.Code<V2(),Index.At(2n),Bool,Unit>:
  Graph.Code{Fn.Code{repeated_vertex},Fn.Code{i => Unit{}}}

# Both argument arrows deliberately refer to the same actual edge.
# [proof->req~predicate-arities~1]
def repeated_valid() -> Graph.Valid(V2(),Index.At(2n),Bool,Unit,Arity.fan_in(2n),repeated_graph(),repeated_map()):
  (v => (repeated_vertex(v),{==}),i => (Unit{},({==},({==},{==}))))

def repeated_binding() -> Graph.CertifiedMap<V2(),Index.At(2n),Bool,Unit,Arity.fan_in(2n),repeated_graph()>:
  Graph.Mapping{repeated_map(),repeated_valid()}

def void_bool(e: Empty) -> Bool:
  match e:

def zero_graph() -> Graph.Shape<Bool,Empty>:
  Graph.Shape{Fn.Code{void_bool},Fn.Code{void_bool}}

def zero_graph_valid() -> Graph.ShapeValid(Bool,Empty,zero_graph()):
  (e => Index.absurd(Fn.RealizationAt(Empty,Bool,Fn.Code{void_bool},e),e),
   e => Index.absurd(Fn.RealizationAt(Empty,Bool,Fn.Code{void_bool},e),e))

def zero_vertex(+b: Bool, v: Arity.Fan<Index.At(0n)>) -> Bool:
  match v:
    case Arity.Center{}:
      b
    case Arity.Member{i}:
      Index.absurd(Bool,Index.empty(i))

def zero_map(+b: Bool) -> Graph.Code<Arity.Fan<Index.At(0n)>,Index.At(0n),Bool,Empty>:
  Graph.Code{Fn.Code{zero_vertex(b)},Fn.identity(Empty)}

def zero_valid(+shape: Graph.Shape<Arity.Fan<Index.At(0n)>,Index.At(0n)>, +b: Bool) ->
    Graph.Valid(Arity.Fan<Index.At(0n)>,Index.At(0n),Bool,Empty,shape,zero_graph(),zero_map(b)):
  (v => (zero_vertex(b,v),{==}),i => Index.absurd(Graph.EdgeAt(Arity.Fan<Index.At(0n)>,Index.At(0n),Bool,Empty,shape,zero_graph(),zero_map(b),i),Index.empty(i)))

# [proof->req~predicate-arities~1]
def zero_in_binding(+b: Bool) -> Graph.CertifiedMap<Arity.Fan<Index.At(0n)>,Index.At(0n),Bool,Empty,Arity.fan_in(0n),zero_graph()>:
  Graph.Mapping{zero_map(b),zero_valid(Arity.fan_in(0n),b)}

def zero_out_binding(+b: Bool) -> Graph.CertifiedMap<Arity.Fan<Index.At(0n)>,Index.At(0n),Bool,Empty,Arity.fan_out(0n),zero_graph()>:
  Graph.Mapping{zero_map(b),zero_valid(Arity.fan_out(0n),b)}

# An empty edge assignment does not determine its isolated center's binding.
# [proof->req~predicate-arities~1]
def isolated_distinct(same: Graph.Same(Arity.Fan<Index.At(0n)>,Index.At(0n),Bool,Empty,zero_map(False{}),zero_map(True{}))) -> Empty:
  match same:
    case (vertices,edges):
      Logic.false_true(vertices(Arity.Center{}))

def read_edge(-V: Data, -E: Data, -W: Data, -F: Data,
               -source: Graph.Shape<V,E>, -target: Graph.Shape<W,F>, -code: Graph.Code<V,E,W,F>, -x: E,
               result: Graph.EdgeAt(V,E,W,F,source,target,code,x)) -> F:
  match result:
    case (y,proof):
      y

def observe_edge(-V: Data, -E: Data, -W: Data, -F: Data,
                  +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +x: E,
                  binding: Graph.CertifiedMap<V,E,W,F,source,target>) -> F:
  match binding:
    case Graph.Mapping{code,valid}:
      match valid:
        case (vertices,edges):
          read_edge(V,E,W,F,source,target,code,x,edges(x))

def observe_vertex(-V: Data, -E: Data, -W: Data, -F: Data,
                    +source: Graph.Shape<V,E>, +target: Graph.Shape<W,F>, +x: V,
                    binding: Graph.CertifiedMap<V,E,W,F,source,target>) -> W:
  match binding:
    case Graph.Mapping{code,valid}:
      match code:
        case Graph.Code{vertex_map,edge_map}:
          match valid:
            case (vertices,edges):
              Fn.observe(V,W,vertex_map,x,vertices)

def bound_edge(+i: Index.At(2n)) -> Index.At(2n):
  observe_edge(V2(),Index.At(2n),Nat,Index.At(2n),Arity.fan_in(2n),bound_graph(),i,bound_binding())

def bound_source_at(+i: Index.At(2n)) -> Nat:
  bound_source(bound_edge(i))

def bound_target_at(+i: Index.At(2n)) -> Nat:
  bound_target(bound_edge(i))

def repeated_edge(+i: Index.At(2n)) -> Unit:
  observe_edge(V2(),Index.At(2n),Bool,Unit,Arity.fan_in(2n),repeated_graph(),i,repeated_binding())

def zero_center(+b: Bool) -> Bool:
  observe_vertex(Arity.Fan<Index.At(0n)>,Index.At(0n),Bool,Empty,Arity.fan_in(0n),zero_graph(),Arity.Center{},zero_in_binding(b))

def upper_fields(upper: Vocabulary.Upper) -> List<&2,Nat>:
  match upper:
    case Vocabulary.Finite{n}:
      [0n,n]
    case Vocabulary.Unbounded{}:
      [1n]

def range_fields(range: Vocabulary.Range) -> List<&2,Nat>:
  match range:
    case Vocabulary.Range{lower,upper}:
      lower <> upper_fields(upper)

def symbol_fields(symbol: Vocabulary.Symbol) -> List<&2,Nat>:
  match symbol:
    case Vocabulary.Inverse{}:
      [0n]
    case Vocabulary.Commutation{}:
      [1n]
    case Vocabulary.KeyFamily{n}:
      [2n,n]
    case Vocabulary.Cover{n}:
      [3n,n]
    case Vocabulary.Disjoint{n}:
      [4n,n]
    case Vocabulary.SetValued{}:
      [5n]
    case Vocabulary.Total{}:
      [6n]
    case Vocabulary.SingleValued{}:
      [7n]
    case Vocabulary.Inclusion{}:
      [8n]
    case Vocabulary.TargetMultiplicity{range}:
      9n <> range_fields(range)
    case Vocabulary.SourceMultiplicity{range}:
      10n <> range_fields(range)

def edge_tag(edge: Unit) -> Nat:
  match edge:
    case Unit{}:
      0n

def main() -> List<&2,Nat>:
  List.concat(&2,Nat,
    [[bound_source_at(first()),bound_target_at(first()),bound_source_at(second()),bound_target_at(second()),
      edge_tag(repeated_edge(first())),edge_tag(repeated_edge(second())),Logic.bool_tag(zero_center(False{})),Logic.bool_tag(zero_center(True{}))],
     symbol_fields(Vocabulary.Inverse{}),symbol_fields(Vocabulary.Commutation{}),
     symbol_fields(Vocabulary.KeyFamily{0n}),symbol_fields(Vocabulary.KeyFamily{2n}),symbol_fields(Vocabulary.Cover{2n}),symbol_fields(Vocabulary.Disjoint{2n}),
     symbol_fields(Vocabulary.SetValued{}),symbol_fields(Vocabulary.Total{}),symbol_fields(Vocabulary.SingleValued{}),symbol_fields(Vocabulary.Inclusion{}),
     symbol_fields(Vocabulary.TargetMultiplicity{Vocabulary.Range{0n,Vocabulary.Finite{0n}}}),
     symbol_fields(Vocabulary.TargetMultiplicity{Vocabulary.Range{0n,Vocabulary.Unbounded{}}}),
     symbol_fields(Vocabulary.SourceMultiplicity{Vocabulary.Range{0n,Vocabulary.Finite{0n}}}),
     symbol_fields(Vocabulary.SourceMultiplicity{Vocabulary.Range{0n,Vocabulary.Unbounded{}}}),
     symbol_fields(Vocabulary.TargetMultiplicity{Vocabulary.Range{3n,Vocabulary.Finite{1n}}})])
