import Base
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
import ./Basic.bend as Basic
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Declarations.bend as Declarations
import ./Fixture.bend as Fixture
import ./Indexing.bend as Indexing
import ./Metadata.bend as MetaData
import ./NegativeFixture.bend as NegativeFixture
import ./ObservationFixture.bend as ObservationFixture
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ./FixtureLAWS.bend as Laws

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
