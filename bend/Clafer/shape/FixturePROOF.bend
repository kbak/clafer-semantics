import Base
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Traversal.bend as Traversal
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./Inclusions.bend as Inclusions
import ./Presence.bend as Presence
import ./Realization.bend as Realization
import ./RealizationFixture.bend as RealizationFixture
import ./Recipe.bend as Recipe
import ./Roles.bend as Roles
import ./Shared.bend as Shared
import ./Slots.bend as Slots
import ./TargetFixture.bend as TargetFixture
import ./FixtureLAWS.bend as Laws

# [proof->req~clafer-individual-shapes~1]
def Laws.candidate_realization():
  RealizationFixture.valid(Fixture.bag(True{}))

# [proof->req~clafer-individual-shapes~1]
def Laws.targetfixture_diagram(flag):
  TargetFixture.diagram(flag)

# [proof->req~clafer-individual-shapes~1]
def Laws.targetfixture_mode_observed(flag,edge):
  TargetFixture.mode_observed(flag,edge)

# [proof->req~clafer-individual-shapes~1]
def Laws.targetfixture_isolated_source(n,edge,same):
  TargetFixture.isolated_source(n,edge,same)

# [proof->req~clafer-individual-shapes~1]
def Laws.targetfixture_isolated_target(n,edge,same):
  TargetFixture.isolated_target(n,edge,same)

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_local_name(kind,parent):
  Fixture.local_name(kind,parent)

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_local_bounds(kind,parent):
  Fixture.local_bounds(kind,parent)

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_abstract_head(kind,parent):
  Fixture.abstract_head(kind,parent)

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_root_only_head(role):
  Fixture.root_only_head(role)

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_root_no_maps(edge):
  Fixture.root_no_maps(edge)

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_reference_root_only_deref(edge):
  Fixture.reference_root_only_deref(edge)

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_head_source():
  Fixture.head_source()

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_head_target():
  Fixture.head_target()

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_shared_head():
  Fixture.shared_head()

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_shared_no_source(role,same):
  Fixture.shared_no_source(role,same)

# [proof->req~clafer-individual-shapes~1]
def Laws.realizationfixture_graph_valid(recipe):
  RealizationFixture.graph_valid(recipe)

# [proof->req~clafer-individual-shapes~1]
def Laws.realizationfixture_modes(recipe):
  RealizationFixture.modes(recipe)

# [proof->req~clafer-individual-shapes~1]
def Laws.realizationfixture_valid(recipe):
  RealizationFixture.valid(recipe)

# [proof->req~clafer-individual-shapes~1]
def Laws.realizationfixture_realization(recipe):
  RealizationFixture.realization(recipe)

# [proof->req~clafer-individual-shapes~1]
def Laws.realizationfixture_wrong_mode_rejected(proof):
  RealizationFixture.wrong_mode_rejected(proof)

# [proof->req~clafer-individual-shapes~1]
def Laws.realizationfixture_inclusions():
  RealizationFixture.inclusions()

# [proof->req~clafer-individual-shapes~1]
def Laws.realizationfixture_included(role):
  RealizationFixture.included(role)

# [proof->req~clafer-individual-shapes~1]
def Laws.realizationfixture_no_super():
  RealizationFixture.no_super()

# [proof->req~clafer-individual-shapes~1]
def Laws.realizationfixture_has_super():
  RealizationFixture.has_super()

# [proof->req~clafer-individual-shapes~1]
def Laws.observations():
  {==}
