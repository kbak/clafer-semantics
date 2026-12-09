import Base
import ./LAWS.bend as Laws
import ./Roles.bend as ImplRoles
import ./Indexing.bend as ImplIndexing
import ./Presence.bend as ImplPresence
import ./Recipe.bend as ImplRecipe
import ./Realization.bend as ImplRealization
import ./Shared.bend as ImplShared
import ./Inclusions.bend as ImplInclusions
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
import ./RealizationFixture.bend as RealizationFixture
import ./Slots.bend as Slots
import ./TargetFixture.bend as TargetFixture


def Laws.roles_graph_valid(kind,parent):
  ImplRoles.graph_valid(kind,parent)

def Laws.roles_source_incidence(P,R,edge):
  ImplRoles.source_incidence(P,R,edge)

def Laws.roles_target_incidence(P,R,edge):
  ImplRoles.target_incidence(P,R,edge)

def Laws.roles_bag_target():
  ImplRoles.bag_target()

def Laws.roles_set_ordinary(role):
  ImplRoles.set_ordinary(role)

def Laws.roles_bag_dereference():
  ImplRoles.bag_dereference()

def Laws.indexing_class_roundtrip(parent,reference,role):
  ImplIndexing.class_roundtrip(parent,reference,role)

def Laws.indexing_class_position(parent,reference,i):
  ImplIndexing.class_position(parent,reference,i)

def Laws.indexing_map_roundtrip(parent,reference,role):
  ImplIndexing.map_roundtrip(parent,reference,role)

def Laws.indexing_map_position(parent,reference,i):
  ImplIndexing.map_position(parent,reference,i)

def Laws.presence_class_present(kind,parent,role):
  ImplPresence.class_present(kind,parent,role)

def Laws.presence_map_present(kind,parent,role):
  ImplPresence.map_present(kind,parent,role)

def Laws.presence_no_basic_target(parent,role):
  ImplPresence.no_basic_target(parent,role)

def Laws.presence_no_parent_source(kind,role):
  ImplPresence.no_parent_source(kind,role)

def Laws.presence_no_parent_maps(kind,map):
  ImplPresence.no_parent_maps(kind,map)

def Laws.presence_root_only_head(role):
  ImplPresence.root_only_head(role)

def Laws.presence_root_no_maps(map):
  ImplPresence.root_no_maps(map)

def Laws.presence_no_head_from_head(kind,parent,edge,is_arrow,is_source):
  ImplPresence.no_head_from_head(kind,parent,edge,is_arrow,is_source)

def Laws.recipe_head(code):
  ImplRecipe.head(code)

def Laws.recipe_name_exact(located):
  ImplRecipe.name_exact(located)

def Laws.recipe_bounds_exact(located):
  ImplRecipe.bounds_exact(located)

def Laws.recipe_parentless_no_source(located,role,no_parent,is_source):
  ImplRecipe.parentless_no_source(located,role,no_parent,is_source)

def Laws.recipe_class_roundtrip(recipe,role):
  ImplRecipe.class_roundtrip(recipe,role)

def Laws.recipe_map_roundtrip(recipe,role):
  ImplRecipe.map_roundtrip(recipe,role)

def Laws.realization_graph_valid(V,E,Id,recipe,target,metadata,binding,valid):
  ImplRealization.graph_valid(V,E,Id,recipe,target,metadata,binding,valid)

def Laws.realization_modes(V,E,Id,recipe,target,metadata,binding,valid):
  ImplRealization.modes(V,E,Id,recipe,target,metadata,binding,valid)

def Laws.realization_mode_at(V,E,Id,recipe,metadata,binding,edge,mapped,same,proof):
  ImplRealization.mode_at(V,E,Id,recipe,metadata,binding,edge,mapped,same,proof)

def Laws.shared_head(sub,sup):
  ImplShared.head(sub,sup)

def Laws.shared_sub_role(sub,sup,role):
  ImplShared.sub_role(sub,sup,role)

def Laws.shared_super_role(sub,sup,role):
  ImplShared.super_role(sub,sup,role)

def Laws.shared_roundtrip(sub,sup,role):
  ImplShared.roundtrip(sub,sup,role)

def Laws.shared_position(sub,sup,i):
  ImplShared.position(sub,sup,i)

def Laws.shared_no_source(sub,sup,role,absent):
  ImplShared.no_source(sub,sup,role,absent)

def Laws.shared_head_sub(sub,sup):
  ImplShared.head_sub(sub,sup)

def Laws.shared_head_super(sub,sup):
  ImplShared.head_super(sub,sup)

def Laws.inclusions_no_super_realized(V,E,Id,sub,target,metadata,first):
  ImplInclusions.no_super_realized(V,E,Id,sub,target,metadata,first)

def Laws.inclusions_with_super(V,E,Id,sub,sup,target,metadata,first,second,inclusions):
  ImplInclusions.with_super(V,E,Id,sub,sup,target,metadata,first,second,inclusions)

def Laws.inclusions_declared(S,A,R,arity,include,V,E,Id,vocabulary,sub,sup,target,P,metadata,first,second,maps,role,defaults,inclusions):
  ImplInclusions.declared(S,A,R,arity,include,V,E,Id,vocabulary,sub,sup,target,P,metadata,first,second,maps,role,defaults,inclusions)

def Laws.inclusions_declared_raw(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,sup,raw,first,second,well_formed,inclusions,role):
  ImplInclusions.declared_raw(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,sup,raw,first,second,well_formed,inclusions,role)

def Laws.inclusions_declared_supported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,sup,cd,first,second,inclusions,role):
  ImplInclusions.declared_supported(S,A,R,arity,include,V,E,Id,registry,vocabulary,sub,sup,cd,first,second,inclusions,role)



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
