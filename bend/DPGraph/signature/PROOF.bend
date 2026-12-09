import Base
import ../semantic/Function.bend as Fn
import ../semantic/Graph.bend as Graph
import ../semantic/Diagram.bend as Diagram
import ./Index.bend as Index
import ./Vocabulary.bend as Vocabulary
import ./Arity.bend as Arity
import ./Binding.bend as Binding
import ./Fixture.bend as Fixture
import ./LAWS.bend as Laws

# [proof->req~predicate-arities~1]
def Laws.fan_in_source(n,i):
  {==}

# [proof->req~predicate-arities~1]
def Laws.fan_in_target(n,i):
  {==}

# [proof->req~predicate-arities~1]
def Laws.fan_out_source(n,i):
  {==}

# [proof->req~predicate-arities~1]
def Laws.fan_out_target(n,i):
  {==}

# [proof->req~predicate-arities~1]
def Laws.unary_source(e):
  {==}

# [proof->req~predicate-arities~1]
def Laws.unary_target(e):
  {==}

# [proof->req~predicate-arities~1]
def Laws.opposite_false_source():
  {==}

# [proof->req~predicate-arities~1]
def Laws.opposite_false_target():
  {==}

# [proof->req~predicate-arities~1]
def Laws.opposite_true_source():
  {==}

# [proof->req~predicate-arities~1]
def Laws.opposite_true_target():
  {==}

# [proof->req~predicate-arities~1]
def Laws.triangle_first_source():
  {==}

# [proof->req~predicate-arities~1]
def Laws.triangle_first_target():
  {==}

# [proof->req~predicate-arities~1]
def Laws.triangle_second_source():
  {==}

# [proof->req~predicate-arities~1]
def Laws.triangle_second_target():
  {==}

# [proof->req~predicate-arities~1]
def Laws.triangle_direct_source():
  {==}

# [proof->req~predicate-arities~1]
def Laws.triangle_direct_target():
  {==}

# [proof->req~predicate-arities~1]
def Laws.set_valued_arity():
  {==}

# [proof->req~predicate-arities~1]
def Laws.total_arity():
  {==}

# [proof->req~predicate-arities~1]
def Laws.single_valued_arity():
  {==}

# [proof->req~predicate-arities~1]
def Laws.inclusion_arity():
  {==}

# [proof->req~predicate-arities~1]
def Laws.target_multiplicity_arity(range):
  {==}

# [proof->req~predicate-arities~1]
def Laws.source_multiplicity_arity(range):
  {==}

# [proof->req~predicate-arities~1]
def Laws.inverse_arity():
  {==}

# [proof->req~predicate-arities~1]
def Laws.commutation_arity():
  {==}

# [proof->req~predicate-arities~1]
def Laws.key_family_arity(n):
  {==}

# [proof->req~predicate-arities~1]
def Laws.cover_arity(n):
  {==}

# [proof->req~predicate-arities~1]
def Laws.disjoint_arity(n):
  {==}

# [proof->req~predicate-arities~1]
def Laws.index_value_zero(n):
  Index.value_zero(n)

# [proof->req~predicate-arities~1]
def Laws.index_value_next(n,i):
  Index.value_next(n,i)

# [proof->req~predicate-arities~1]
def Laws.arity_shape_valid(symbol):
  Arity.shape_valid(symbol)

# [proof->req~predicate-arities~1]
def Laws.arity_signature():
  Arity.signature()

# [proof->req~predicate-arities~1]
def Laws.arity_zero_vertex(vertex):
  Arity.zero_vertex(vertex)

# [proof->req~predicate-arities~1]
def Laws.binding_vertex(V,E,target,symbol,binding,vertex):
  Binding.vertex(V,E,target,symbol,binding,vertex)

# [proof->req~predicate-arities~1]
def Laws.binding_edge(V,E,target,symbol,binding,edge):
  Binding.edge(V,E,target,symbol,binding,edge)

# [proof->req~predicate-arities~1]
def Laws.binding_same_vertices(V,E,symbol,first,second,same):
  Binding.same_vertices(V,E,symbol,first,second,same)

# [proof->req~predicate-arities~1]
def Laws.binding_same_edges(V,E,symbol,first,second,same):
  Binding.same_edges(V,E,symbol,first,second,same)

# [proof->req~predicate-arities~1]
def Laws.binding_same_from_actions(V,E,symbol,first,second,vertices,edges):
  Binding.same_from_actions(V,E,symbol,first,second,vertices,edges)

# [proof->req~predicate-arities~1]
def Laws.binding_compose(V,E,W,F,target,next,symbol,binding,map):
  Binding.compose(V,E,W,F,target,next,symbol,binding,map)

# [proof->req~predicate-arities~1]
def Laws.binding_compose_actions(V,E,W,F,target,next,symbol,binding,map):
  Binding.compose_actions(V,E,W,F,target,next,symbol,binding,map)

# [proof->req~predicate-arities~1]
def Laws.binding_endpoints(V,E,target,symbol,binding,valid):
  Binding.endpoints(V,E,target,symbol,binding,valid)

# [proof->req~predicate-arities~1]
def Laws.binding_declared(V,E,target,P,symbol,binding,valid,member):
  Binding.declared(V,E,target,P,symbol,binding,valid,member)

# [proof->req~predicate-arities~1]
def Laws.binding_preserves(V,E,W,F,source,target,P,Q,map,symbol,binding,declaration):
  Binding.preserves(V,E,W,F,source,target,P,Q,map,symbol,binding,declaration)

# [proof->req~predicate-arities~1]
def Laws.binding_formula_binding(V,E,target,formula):
  Binding.formula_binding(V,E,target,formula)

# [proof->req~predicate-arities~1]
def Laws.binding_translate_symbol(V,E,W,F,target,next,formula,map):
  Binding.translate_symbol(V,E,W,F,target,next,formula,map)

# [proof->req~predicate-arities~1]
def Laws.fixture_bound_graph_valid():
  Fixture.bound_graph_valid()

# [proof->req~predicate-arities~1]
def Laws.fixture_bound_binding():
  Fixture.bound_binding()

# [proof->req~predicate-arities~1]
def Laws.fixture_cover_binding():
  Fixture.cover_binding()

# [proof->req~predicate-arities~1]
def Laws.fixture_disjoint_binding():
  Fixture.disjoint_binding()

# [proof->req~predicate-arities~1]
def Laws.fixture_repeated_graph_valid():
  Fixture.repeated_graph_valid()

# [proof->req~predicate-arities~1]
def Laws.fixture_repeated_binding():
  Fixture.repeated_binding()

# [proof->req~predicate-arities~1]
def Laws.fixture_zero_graph_valid():
  Fixture.zero_graph_valid()

# [proof->req~predicate-arities~1]
def Laws.fixture_zero_in_binding(b):
  Fixture.zero_in_binding(b)

# [proof->req~predicate-arities~1]
def Laws.fixture_zero_out_binding(b):
  Fixture.zero_out_binding(b)

# [proof->req~predicate-arities~1]
def Laws.fixture_isolated_distinct(same):
  Fixture.isolated_distinct(same)

# [proof->req~predicate-arities~1]
def Laws.bound_first_source():
  {==}

# [proof->req~predicate-arities~1]
def Laws.bound_first_target():
  {==}

# [proof->req~predicate-arities~1]
def Laws.bound_second_source():
  {==}

# [proof->req~predicate-arities~1]
def Laws.bound_second_target():
  {==}

# [proof->req~predicate-arities~1]
def Laws.repeated_edge(i):
  {==}

# [proof->req~predicate-arities~1]
def Laws.zero_center(b):
  {==}

# [proof->req~predicate-arities~1]
def Laws.observations():
  {==}
