import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ./Index.bend as Index
import ./Vocabulary.bend as Vocabulary
import ./Arity.bend as Arity
import ./Binding.bend as Binding
import ./Fixture.bend as Fixture

law fan_in_source:
  for +n: Nat
  for +i: Index.At(n)
  {Arity.fan_in_source(n,i) == Arity.Member{i} : Arity.Fan<Index.At(n)>}

law fan_in_target:
  for +n: Nat
  for +i: Index.At(n)
  {Arity.fan_in_target(n,i) == Arity.Center{} : Arity.Fan<Index.At(n)>}

law fan_out_source:
  for +n: Nat
  for +i: Index.At(n)
  {Arity.fan_out_source(n,i) == Arity.Center{} : Arity.Fan<Index.At(n)>}

law fan_out_target:
  for +n: Nat
  for +i: Index.At(n)
  {Arity.fan_out_target(n,i) == Arity.Member{i} : Arity.Fan<Index.At(n)>}

law unary_source:
  for +e: Unit
  {Arity.unary_source(e) == Arity.Source{} : Arity.Unary}

law unary_target:
  for +e: Unit
  {Arity.unary_target(e) == Arity.Target{} : Arity.Unary}

law opposite_false_source:
  {Arity.opposite_source(False{}) == Arity.Left{} : Arity.Opposite}

law opposite_false_target:
  {Arity.opposite_target(False{}) == Arity.Right{} : Arity.Opposite}

law opposite_true_source:
  {Arity.opposite_source(True{}) == Arity.Right{} : Arity.Opposite}

law opposite_true_target:
  {Arity.opposite_target(True{}) == Arity.Left{} : Arity.Opposite}

law triangle_first_source:
  {Arity.triangle_source(Arity.FirstArrow{}) == Arity.First{} : Arity.Triangle}

law triangle_first_target:
  {Arity.triangle_target(Arity.FirstArrow{}) == Arity.Middle{} : Arity.Triangle}

law triangle_second_source:
  {Arity.triangle_source(Arity.SecondArrow{}) == Arity.Middle{} : Arity.Triangle}

law triangle_second_target:
  {Arity.triangle_target(Arity.SecondArrow{}) == Arity.Last{} : Arity.Triangle}

law triangle_direct_source:
  {Arity.triangle_source(Arity.DirectArrow{}) == Arity.First{} : Arity.Triangle}

law triangle_direct_target:
  {Arity.triangle_target(Arity.DirectArrow{}) == Arity.Last{} : Arity.Triangle}

law set_valued_arity:
  {Arity.shape(Vocabulary.SetValued{}) == Arity.unary() : Graph.Shape<Arity.Unary,Unit>}

law total_arity:
  {Arity.shape(Vocabulary.Total{}) == Arity.unary() : Graph.Shape<Arity.Unary,Unit>}

law single_valued_arity:
  {Arity.shape(Vocabulary.SingleValued{}) == Arity.unary() : Graph.Shape<Arity.Unary,Unit>}

law inclusion_arity:
  {Arity.shape(Vocabulary.Inclusion{}) == Arity.unary() : Graph.Shape<Arity.Unary,Unit>}

law target_multiplicity_arity:
  for +range: Vocabulary.Range
  {Arity.shape(Vocabulary.TargetMultiplicity{range}) == Arity.unary() : Graph.Shape<Arity.Unary,Unit>}

law source_multiplicity_arity:
  for +range: Vocabulary.Range
  {Arity.shape(Vocabulary.SourceMultiplicity{range}) == Arity.unary() : Graph.Shape<Arity.Unary,Unit>}

law inverse_arity:
  {Arity.shape(Vocabulary.Inverse{}) == Arity.opposite() : Graph.Shape<Arity.Opposite,Bool>}

law commutation_arity:
  {Arity.shape(Vocabulary.Commutation{}) == Arity.triangle() : Graph.Shape<Arity.Triangle,Arity.TriangleEdge>}

law key_family_arity:
  for +n: Nat
  {Arity.shape(Vocabulary.KeyFamily{n}) == Arity.fan_out(n) : Graph.Shape<Arity.Fan<Index.At(n)>,Index.At(n)>}

law cover_arity:
  for +n: Nat
  {Arity.shape(Vocabulary.Cover{n}) == Arity.fan_in(n) : Graph.Shape<Arity.Fan<Index.At(n)>,Index.At(n)>}

law disjoint_arity:
  for +n: Nat
  {Arity.shape(Vocabulary.Disjoint{n}) == Arity.fan_in(n) : Graph.Shape<Arity.Fan<Index.At(n)>,Index.At(n)>}

law index_value_zero:
  for +n: Nat
  {Index.value(1n+n,Index.zero(n)) == 0n : Nat}

law index_value_next:
  for +n: Nat
  for +i: Index.At(n)
  {Index.value(1n+n,Index.next(n,i)) == 1n+Index.value(n,i) : Nat}

law arity_shape_valid:
  for symbol: Vocabulary.Symbol
  Graph.ShapeValid(Arity.vertices(symbol),Arity.edges(symbol),Arity.shape(symbol))

law arity_signature:
  Diagram.Signature<Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape>

law arity_zero_vertex:
  for +vertex: Arity.Fan<Index.At(0n)>
  {vertex == Arity.Center{} : Arity.Fan<Index.At(0n)>}

law binding_vertex:
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for +symbol: Vocabulary.Symbol
  for binding: Binding.Binding(V,E,target,symbol)
  for +vertex: Arity.vertices(symbol)
  Fn.RealizationAt(Arity.vertices(symbol),V,Graph.vertex_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,Binding.underlying(V,E,target,symbol,binding)),vertex)

law binding_edge:
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for +symbol: Vocabulary.Symbol
  for binding: Binding.Binding(V,E,target,symbol)
  for +edge: Arity.edges(symbol)
  Graph.EdgeAt(Arity.vertices(symbol),Arity.edges(symbol),V,E,Arity.shape(symbol),target,Binding.underlying(V,E,target,symbol,binding),edge)

law binding_same_vertices:
  for -V: Data
  for -E: Data
  for +symbol: Vocabulary.Symbol
  for +first: Binding.Code(V,E,symbol)
  for +second: Binding.Code(V,E,symbol)
  for same: Binding.Same(V,E,symbol,first,second)
  Fn.Same(Arity.vertices(symbol),V,Graph.vertex_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,first),Graph.vertex_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,second))

law binding_same_edges:
  for -V: Data
  for -E: Data
  for +symbol: Vocabulary.Symbol
  for +first: Binding.Code(V,E,symbol)
  for +second: Binding.Code(V,E,symbol)
  for same: Binding.Same(V,E,symbol,first,second)
  Fn.Same(Arity.edges(symbol),E,Graph.edge_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,first),Graph.edge_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,second))

law binding_same_from_actions:
  for -V: Data
  for -E: Data
  for +symbol: Vocabulary.Symbol
  for +first: Binding.Code(V,E,symbol)
  for +second: Binding.Code(V,E,symbol)
  for vertices: Fn.Same(Arity.vertices(symbol),V,Graph.vertex_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,first),Graph.vertex_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,second))
  for edges: Fn.Same(Arity.edges(symbol),E,Graph.edge_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,first),Graph.edge_code(Arity.vertices(symbol),Arity.edges(symbol),V,E,second))
  Binding.Same(V,E,symbol,first,second)

law binding_compose:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +target: Graph.Shape<V,E>
  for +next: Graph.Shape<W,F>
  for +symbol: Vocabulary.Symbol
  for binding: Binding.Binding(V,E,target,symbol)
  for map: Graph.CertifiedMap<V,E,W,F,target,next>
  Binding.Binding(W,F,next,symbol)

law binding_compose_actions:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +target: Graph.Shape<V,E>
  for +next: Graph.Shape<W,F>
  for +symbol: Vocabulary.Symbol
  for binding: Binding.Binding(V,E,target,symbol)
  for map: Graph.CertifiedMap<V,E,W,F,target,next>
  Binding.Same(W,F,symbol,Binding.underlying(W,F,next,symbol,Binding.compose(V,E,W,F,target,next,symbol,binding,map)),
      Graph.compose(Arity.vertices(symbol),Arity.edges(symbol),V,E,W,F,Binding.underlying(V,E,target,symbol,binding),Binding.map_code(V,E,W,F,target,next,map)))

law binding_endpoints:
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for +symbol: Vocabulary.Symbol
  for +binding: Binding.Code(V,E,symbol)
  for valid: Binding.Valid(V,E,target,symbol,binding)
  Binding.GraphCommutes(Arity.vertices(symbol),Arity.edges(symbol),V,E,Arity.shape(symbol),target,binding)

law binding_declared:
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for -P: @p: Vocabulary.Symbol -> @b: Binding.Code(V,E,p) -> Type
  for +symbol: Vocabulary.Symbol
  for +binding: Binding.Code(V,E,symbol)
  for valid: Binding.Valid(V,E,target,symbol,binding)
  for member: P(symbol,binding)
  Binding.Declared(V,E,target,P,symbol,binding)

law binding_preserves:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +source: Graph.Shape<V,E>
  for +target: Graph.Shape<W,F>
  for -P: @p: Vocabulary.Symbol -> @b: Binding.Code(V,E,p) -> Type
  for -Q: @p: Vocabulary.Symbol -> @b: Binding.Code(W,F,p) -> Type
  for map: Binding.Hom(V,E,W,F,source,target,P,Q)
  for +symbol: Vocabulary.Symbol
  for +binding: Binding.Code(V,E,symbol)
  for declaration: Binding.Declared(V,E,source,P,symbol,binding)
  Diagram.Preserved(Vocabulary.Symbol,Arity.vertices,Arity.edges,Arity.shape,V,E,W,F,source,target,P,Q,map,symbol,binding)

law binding_formula_binding:
  for -V: Data
  for -E: Data
  for +target: Graph.Shape<V,E>
  for formula: Binding.Formula<V,E,target>
  Binding.Binding(V,E,target,Binding.formula_symbol(V,E,target,formula))

law binding_translate_symbol:
  for -V: Data
  for -E: Data
  for -W: Data
  for -F: Data
  for +target: Graph.Shape<V,E>
  for +next: Graph.Shape<W,F>
  for formula: Binding.Formula<V,E,target>
  for map: Graph.CertifiedMap<V,E,W,F,target,next>
  {Binding.formula_symbol(W,F,next,Binding.translate(V,E,W,F,target,next,formula,map)) == Binding.formula_symbol(V,E,target,formula) : Vocabulary.Symbol}

law fixture_bound_graph_valid:
  Graph.ShapeValid(Nat,Index.At(2n),Fixture.bound_graph())

law fixture_bound_binding:
  Graph.CertifiedMap<Fixture.V2(),Index.At(2n),Nat,Index.At(2n),Arity.fan_in(2n),Fixture.bound_graph()>

law fixture_cover_binding:
  Graph.CertifiedMap<Arity.vertices(Vocabulary.Cover{2n}),Arity.edges(Vocabulary.Cover{2n}),Nat,Index.At(2n),Arity.shape(Vocabulary.Cover{2n}),Fixture.bound_graph()>

law fixture_disjoint_binding:
  Graph.CertifiedMap<Arity.vertices(Vocabulary.Disjoint{2n}),Arity.edges(Vocabulary.Disjoint{2n}),Nat,Index.At(2n),Arity.shape(Vocabulary.Disjoint{2n}),Fixture.bound_graph()>

law fixture_repeated_graph_valid:
  Graph.ShapeValid(Bool,Unit,Fixture.repeated_graph())

law fixture_repeated_binding:
  Graph.CertifiedMap<Fixture.V2(),Index.At(2n),Bool,Unit,Arity.fan_in(2n),Fixture.repeated_graph()>

law fixture_zero_graph_valid:
  Graph.ShapeValid(Bool,Empty,Fixture.zero_graph())

law fixture_zero_in_binding:
  for +b: Bool
  Graph.CertifiedMap<Arity.Fan<Index.At(0n)>,Index.At(0n),Bool,Empty,Arity.fan_in(0n),Fixture.zero_graph()>

law fixture_zero_out_binding:
  for +b: Bool
  Graph.CertifiedMap<Arity.Fan<Index.At(0n)>,Index.At(0n),Bool,Empty,Arity.fan_out(0n),Fixture.zero_graph()>

law fixture_isolated_distinct:
  for same: Graph.Same(Arity.Fan<Index.At(0n)>,Index.At(0n),Bool,Empty,Fixture.zero_map(False{}),Fixture.zero_map(True{}))
  Empty

law bound_first_source:
  {Fixture.bound_source_at(Fixture.first()) == 0n : Nat}

law bound_first_target:
  {Fixture.bound_target_at(Fixture.first()) == 2n : Nat}

law bound_second_source:
  {Fixture.bound_source_at(Fixture.second()) == 1n : Nat}

law bound_second_target:
  {Fixture.bound_target_at(Fixture.second()) == 2n : Nat}

law repeated_edge:
  for +i: Index.At(2n)
  {Fixture.repeated_edge(i) == Unit{} : Unit}

law zero_center:
  for +b: Bool
  {Fixture.zero_center(b) == b : Bool}

law observations:
  {Fixture.main() == [0n,2n,1n,2n,0n,0n,0n,1n,0n,1n,2n,0n,2n,2n,3n,2n,4n,2n,5n,6n,7n,8n,9n,0n,0n,0n,9n,0n,1n,10n,0n,0n,0n,10n,0n,1n,9n,3n,0n,1n] : List<&2,Nat>}
