import Base
import ../../DPGraph/ambient/Vertex.bend as Vertex
import ../../DPGraph/inclusion/Ambient.bend as Ambient
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../metamodel/Shape.bend as Shape
import ../realization/Bank.bend as Bank
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../vocabulary/Formula.bend as Formula
import ./Basic.bend as Basic
import ./BooleanPaths.bend as BooleanPaths
import ./Candidate.bend as Candidate
import ./Classification.bend as Classification
import ./EmptyBank.bend as EmptyBank
import ./Extents.bend as Extents
import ./Fixture.bend as Fixture
import ./Membership.bend as Membership
import ./Names.bend as Names
import ./Observation.bend as Observation
import ./Reserved.bend as Reserved
import ./Subset.bend as Subset
import ./Tags.bend as Tags
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-realization~1]
def Laws.booleanpaths_unique(x,y,p,q):
  BooleanPaths.unique(x,y,p,q)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.booleanpaths_true_unique(x,p,q):
  BooleanPaths.true_unique(x,p,q)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.names_same_to_equal(a,b,same):
  Names.same_to_equal(a,b,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_vertex_injective(V,E,F,S,x,y,same):
  Tags.vertex_injective(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_arrow_injective(V,E,F,S,x,y,same):
  Tags.arrow_injective(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_formula_injective(V,E,F,S,x,y,same):
  Tags.formula_injective(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_symbol_injective(V,E,F,S,x,y,same):
  Tags.symbol_injective(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_text_injective(V,E,F,S,x,y,same):
  Tags.text_injective(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_vertex_arrow_disjoint(V,E,F,S,x,y,same):
  Tags.vertex_arrow_disjoint(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_vertex_formula_disjoint(V,E,F,S,x,y,same):
  Tags.vertex_formula_disjoint(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_vertex_symbol_disjoint(V,E,F,S,x,y,same):
  Tags.vertex_symbol_disjoint(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_vertex_text_disjoint(V,E,F,S,x,y,same):
  Tags.vertex_text_disjoint(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_arrow_formula_disjoint(V,E,F,S,x,y,same):
  Tags.arrow_formula_disjoint(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_arrow_symbol_disjoint(V,E,F,S,x,y,same):
  Tags.arrow_symbol_disjoint(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_arrow_text_disjoint(V,E,F,S,x,y,same):
  Tags.arrow_text_disjoint(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_formula_symbol_disjoint(V,E,F,S,x,y,same):
  Tags.formula_symbol_disjoint(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_formula_text_disjoint(V,E,F,S,x,y,same):
  Tags.formula_text_disjoint(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.tags_symbol_text_disjoint(V,E,F,S,x,y,same):
  Tags.symbol_text_disjoint(V,E,F,S,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.subset_injective(A,predicate,x,y,same):
  Subset.injective(A,predicate,x,y,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.subset_projection_valid(A,predicate):
  Subset.projection_valid(A,predicate)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.subset_admitted(A,predicate,x):
  Subset.admitted(A,predicate,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.subset_make_underlying(A,predicate,x,proof):
  Subset.make_underlying(A,predicate,x,proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.basic_classifiers_valid(V,E,F,S):
  Basic.classifiers_valid(V,E,F,S)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.basic_classes_valid(V,E,F,S):
  Basic.classes_valid(V,E,F,S)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.basic_maps_valid(V,E,F,S):
  Basic.maps_valid(V,E,F,S)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.basic_formulas_valid(V,E,F,S):
  Basic.formulas_valid(V,E,F,S)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.basic_symbols_valid(V,E,F,S):
  Basic.symbols_valid(V,E,F,S)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.basic_strings_valid(V,E,F,S):
  Basic.strings_valid(V,E,F,S)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.basic_subset_valid(A,U,predicate,embedding,valid):
  Basic.subset_valid(A,U,predicate,embedding,valid)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.basic_classifiers_cover(V,E,F,S,x):
  Basic.classifiers_cover(V,E,F,S,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.basic_subset_identity(A,U,predicate,embedding,x):
  Basic.subset_identity(A,U,predicate,embedding,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.membership_predefined_member(V,E,Id,metadata,v,i,member):
  Membership.predefined_member(V,E,Id,metadata,v,i,member)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.membership_predefined_index(V,E,Id,metadata,live,x):
  Membership.predefined_index(V,E,Id,metadata,live,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.membership_inclusion_member(V,E,Id,metadata,e,member):
  Membership.inclusion_member(V,E,Id,metadata,e,member)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.membership_inclusion_exact(V,E,Id,metadata,live,x):
  Membership.inclusion_exact(V,E,Id,metadata,live,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.membership_class_partition(V,E,Id,registry,metadata,kinds,annotations,x):
  Membership.class_partition(V,E,Id,registry,metadata,kinds,annotations,x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.membership_subclass_carriers(V,E,Id,registry,metadata,v,partition):
  Membership.subclass_carriers(V,E,Id,registry,metadata,v,partition)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.membership_class_disjoint(V,E,Id,registry,metadata,v,kinds,annotations,single,domain):
  Membership.class_disjoint(V,E,Id,registry,metadata,v,kinds,annotations,single,domain)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.reserved_valid(V,E,F,S,Id,H,registry,image,proof):
  Reserved.valid(V,E,F,S,Id,H,registry,image,proof)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.reserved_all_names(Id,H,registry,image,proof,i):
  Reserved.all_names(Id,H,registry,image,proof,i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.reserved_only_names(Id,H,registry,image,proof,h):
  Reserved.only_names(Id,H,registry,image,proof,h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.reserved_duplicate_names(Id,H,registry,image,proof,i,j,same):
  Reserved.duplicate_names(Id,H,registry,image,proof,i,j,same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.extents_valid(V,E,F,S,Id,H,registry,metadata,image,exact,node):
  Extents.valid(V,E,F,S,Id,H,registry,metadata,image,exact,node)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.extents_admitted(V,E,F,S,Id,H,registry,metadata,image,image_admitted,node):
  Extents.admitted(V,E,F,S,Id,H,registry,metadata,image,image_admitted,node)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.emptybank_exact(S,A,R,arity,V,E,shape):
  EmptyBank.exact(S,A,R,arity,V,E,shape)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_reserved_complete(i):
  Fixture.reserved_complete(i)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_exact_image():
  Fixture.exact_image()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_duplicate_registry_names():
  Fixture.duplicate_registry_names()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_unrealized_name():
  Fixture.unrealized_name()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_no_extra_name(h):
  Fixture.no_extra_name(h)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_extents_valid(n):
  Fixture.extents_valid(n)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_same_class_names():
  Fixture.same_class_names()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_classes_distinct(same):
  Fixture.classes_distinct(same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_parallel_distinct(same):
  Fixture.parallel_distinct(same)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_no_predefined(x):
  Fixture.no_predefined(x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_formulas(x):
  Fixture.empty_formulas(x)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_all_symbols(symbol):
  Fixture.all_symbols(symbol)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_all_strings(name):
  Fixture.all_strings(name)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_singleton_partition():
  Fixture.singleton_partition()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_primitive_partition():
  Fixture.primitive_partition()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_inclusion_retained(e):
  Fixture.inclusion_retained(e)

# [proof->req~formalcd-metamodel-realization~1]
def Laws.fixture_empty_bank():
  Fixture.empty_bank()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.candidate_shape_valid():
  Candidate.shape_valid()

# [proof->req~formalcd-metamodel-realization~1]
def Laws.observations():
  {==}
