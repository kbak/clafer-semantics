import Base
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../structure/Arrow.bend as Arrow
import ../structure/Metadata.bend as Metadata
import ../structure/Name.bend as Name
import ../structure/Raw.bend as Raw
import ../structure/Supported.bend as Supported
import ../vc/Graph.bend as Shape
import ../vc/Shape.bend as VC
import ../vc/Vocabulary.bend as Meta
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as FormulaEquality
import ./Basic.bend as Basic
import ./Bindings.bend as Bindings
import ./Candidate.bend as Candidate
import ./Declarations.bend as Declarations
import ./Fixture.bend as Fixture
import ./Metadata.bend as MetaData
import ./Observation.bend as Observation
import ./SyntaxLAWS.bend as Laws

# [proof->req~formalcd-figure21-example~1]
def Laws.candidate_server_bound():
  {==}

# [proof->req~formalcd-figure21-example~1]
def Laws.metadata_naming():
  MetaData.naming()

# [proof->req~formalcd-figure21-example~1]
def Laws.metadata_live():
  MetaData.live()

# [proof->req~formalcd-figure21-example~1]
def Laws.bindings_inclusions_valid():
  Bindings.inclusions_valid()

# [proof->req~formalcd-figure21-example~1]
def Laws.bindings_opposite_valid():
  Bindings.opposite_valid()

# [proof->req~formalcd-figure21-example~1]
def Laws.declarations_valid(d):
  Declarations.valid(d)

# [proof->req~formalcd-figure21-example~1]
def Laws.declarations_indexed(d):
  Declarations.indexed(d)

# [proof->req~formalcd-figure21-example~1]
def Laws.declarations_respects(p,b,c,same,mem):
  Declarations.respects(p,b,c,same,mem)

# [proof->req~formalcd-figure21-example~1]
def Laws.basic_well_formed():
  Basic.well_formed()

# [proof->req~formalcd-figure21-example~1]
def Laws.basic_diagram():
  Basic.diagram()

# [proof->req~formalcd-figure21-example~1]
def Laws.observation_respects(f,g,same):
  Observation.respects(f,g,same)

# [proof->req~formalcd-figure21-example~1]
def Laws.observation_declaration_exact(d):
  Observation.declaration_exact(d)

# [proof->req~formalcd-figure21-example~1]
def Laws.observation_declaration_injective(a,b,same):
  Observation.declaration_injective(a,b,same)

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_nodes_complete(x):
  Fixture.nodes_complete(x)

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_edges_complete(x):
  Fixture.edges_complete(x)

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_inventory_complete(x):
  Fixture.inventory_complete(x)

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_indexed_member(f,valid,entry):
  Fixture.indexed_member(f,valid,entry)

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_actual_member(d):
  Fixture.actual_member(d)

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_reflected(f,mem):
  Fixture.reflected(f,mem)

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_metadata_live():
  Fixture.metadata_live()

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_vc_vertex_action(x):
  Fixture.vc_vertex_action(x)

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_vc_edge_action(x):
  Fixture.vc_edge_action(x)

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_inclusions_distinct(h):
  Fixture.inclusions_distinct(h)

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_same_name():
  Fixture.same_name()

# [proof->req~formalcd-figure21-example~1]
def Laws.fixture_int_annotation():
  Fixture.int_annotation()

# [proof->req~formalcd-figure21-example~1]
def Laws.observations():
  {==}
