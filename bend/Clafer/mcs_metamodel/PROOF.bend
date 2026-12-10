import Base
import ./LAWS.bend as Laws
import ./Shape.bend as ImplShape
import ./Indexing.bend as ImplIndexing
import ./Vocabulary.bend as ImplVocabulary
import ./Bindings.bend as ImplBindings
import ./Metadata.bend as ImplMetadata
import ./Declarations.bend as ImplDeclarations
import ./Basic.bend as ImplBasic
import ./Facts.bend as ImplFacts
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Extension.bend as Extension
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../syntax/Defaults.bend as Defaults
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./NegativeFixture.bend as NegativeFixture
import ./ObservationFixture.bend as ObservationFixture


def Laws.shape_valid():
  ImplShape.valid()

def Laws.indexing_node_roundtrip(x):
  ImplIndexing.node_roundtrip(x)

def Laws.indexing_node_position(i):
  ImplIndexing.node_position(i)

def Laws.indexing_node_injective(x,y,h):
  ImplIndexing.node_injective(x,y,h)

def Laws.indexing_edge_roundtrip(x):
  ImplIndexing.edge_roundtrip(x)

def Laws.indexing_edge_position(i):
  ImplIndexing.edge_position(i)

def Laws.indexing_edge_injective(x,y,h):
  ImplIndexing.edge_injective(x,y,h)

def Laws.vocabulary_signature():
  ImplVocabulary.signature()

def Laws.vocabulary_valid():
  ImplVocabulary.valid()

def Laws.vocabulary_discipline_valid(p):
  ImplVocabulary.discipline_valid(p)

def Laws.bindings_partition_valid():
  ImplBindings.partition_valid()

def Laws.bindings_key_valid():
  ImplBindings.key_valid()

def Laws.metadata_naming():
  ImplMetadata.naming()

def Laws.metadata_live():
  ImplMetadata.live()

def Laws.metadata_correction_boundary():
  ImplMetadata.correction_boundary()

def Laws.metadata_args_flags():
  ImplMetadata.args_flags()

def Laws.declarations_valid(item):
  ImplDeclarations.valid(item)

def Laws.declarations_indexed(item):
  ImplDeclarations.indexed(item)

def Laws.declarations_respects(p,b,c,same,member):
  ImplDeclarations.respects(p,b,c,same,member)

def Laws.declarations_corrected_declared(edge,enabled):
  ImplDeclarations.corrected_declared(edge,enabled)

def Laws.declarations_ownership_declared(edge,enabled):
  ImplDeclarations.ownership_declared(edge,enabled)

def Laws.declarations_args_total_declared():
  ImplDeclarations.args_total_declared()

def Laws.declarations_literal_key_declared():
  ImplDeclarations.literal_key_declared()

def Laws.basic_inclusion(edge,proof):
  ImplBasic.inclusion(edge,proof)

def Laws.basic_ordinary(edge,proof):
  ImplBasic.ordinary(edge,proof)

def Laws.basic_well_formed():
  ImplBasic.well_formed()

def Laws.basic_diagram():
  ImplBasic.diagram()

def Laws.facts_partition_vertex_center():
  ImplFacts.partition_vertex_center()

def Laws.facts_partition_vertex_class():
  ImplFacts.partition_vertex_class()

def Laws.facts_partition_vertex_map():
  ImplFacts.partition_vertex_map()

def Laws.facts_partition_edge_class():
  ImplFacts.partition_edge_class()

def Laws.facts_partition_edge_map():
  ImplFacts.partition_edge_map()

def Laws.facts_key_vertex_center():
  ImplFacts.key_vertex_center()

def Laws.facts_key_vertex_map():
  ImplFacts.key_vertex_map()

def Laws.facts_key_vertex_signature():
  ImplFacts.key_vertex_signature()

def Laws.facts_key_edge_args():
  ImplFacts.key_edge_args()

def Laws.facts_key_edge_pred():
  ImplFacts.key_edge_pred()

def Laws.facts_discipline_vertex(p,x):
  ImplFacts.discipline_vertex(p,x)

def Laws.facts_discipline_edge(p,x):
  ImplFacts.discipline_edge(p,x)

def Laws.facts_corrected_headmap():
  ImplFacts.corrected_headmap()

def Laws.facts_corrected_parentmap():
  ImplFacts.corrected_parentmap()

def Laws.facts_corrected_drefmap():
  ImplFacts.corrected_drefmap()

def Laws.facts_corrected_targetmap():
  ImplFacts.corrected_targetmap()

def Laws.facts_corrected_supers():
  ImplFacts.corrected_supers()

def Laws.facts_corrected_superh():
  ImplFacts.corrected_superh()

def Laws.facts_corrected_supert():
  ImplFacts.corrected_supert()

def Laws.facts_ownership_headclass():
  ImplFacts.ownership_headclass()

def Laws.facts_ownership_formulas():
  ImplFacts.ownership_formulas()



# [proof->req~clafer-mcs-metamodel~1]
def Laws.candidate_corrected():
  Fixture.parent_corrected()

# [proof->req~clafer-mcs-metamodel~1]
def Laws.candidate_valid():
  Candidate.valid()

# [proof->req~clafer-mcs-metamodel~1]
def Laws.observationfixture_set_args_respects(f,g,same):
  ObservationFixture.set_args_respects(f,g,same)

# [proof->req~clafer-mcs-metamodel~1]
def Laws.observationfixture_source_parent_respects(f,g,same):
  ObservationFixture.source_parent_respects(f,g,same)

# [proof->req~clafer-mcs-metamodel~1]
def Laws.negativefixture_one_parent_rejected(member):
  NegativeFixture.one_parent_rejected(member)

# [proof->req~clafer-mcs-metamodel~1]
def Laws.negativefixture_args_set_rejected(member):
  NegativeFixture.args_set_rejected(member)

# [proof->req~clafer-mcs-metamodel~1]
def Laws.fixture_nodes_complete(x):
  Fixture.nodes_complete(x)

# [proof->req~clafer-mcs-metamodel~1]
def Laws.fixture_nodes_unique():
  Fixture.nodes_unique()

# [proof->req~clafer-mcs-metamodel~1]
def Laws.fixture_edges_complete(x):
  Fixture.edges_complete(x)

# [proof->req~clafer-mcs-metamodel~1]
def Laws.fixture_edges_unique():
  Fixture.edges_unique()

# [proof->req~clafer-mcs-metamodel~1]
def Laws.fixture_seven_corrected():
  Fixture.seven_corrected()

# [proof->req~clafer-mcs-metamodel~1]
def Laws.fixture_declared(item):
  Fixture.declared(item)

# [proof->req~clafer-mcs-metamodel~1]
def Laws.fixture_parent_corrected():
  Fixture.parent_corrected()

# [proof->req~clafer-mcs-metamodel~1]
def Laws.fixture_head_name_equal():
  Fixture.head_name_equal()

# [proof->req~clafer-mcs-metamodel~1]
def Laws.fixture_head_identity_distinct(same):
  Fixture.head_identity_distinct(same)

# [proof->req~clafer-mcs-metamodel~1]
def Laws.fixture_args_bag():
  Fixture.args_bag()

# [proof->req~clafer-mcs-metamodel~1]
def Laws.observations():
  {==}
