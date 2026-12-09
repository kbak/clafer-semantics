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
import ../vocabulary/Code.bend as Vocabulary
import ../vocabulary/Extension.bend as Extension
import ../vocabulary/Formula.bend as Formula
import ../vocabulary/FormulaEquality.bend as FormulaEquality
import ./Basic.bend as Basic
import ./Bindings.bend as Bindings
import ./Candidate.bend as Candidate
import ./Declarations.bend as Declarations
import ./Facts.bend as Facts
import ./Fixture.bend as Fixture
import ./Metadata.bend as MetaData
import ./Observation.bend as Observation
import ./Shape.bend as Shape
import ./Vocabulary.bend as Meta
import ./LAWS.bend as Laws

# [proof->req~formalcd-metamodel-shape~1]
def Laws.candidate_args_total():
  Formula.refl(Meta.Symbol(),Extension.vertices(Meta.Discipline,Meta.extra_vertices),Extension.edges(Meta.Discipline,Meta.extra_edges),Shape.Node,Shape.Edge,Declarations.args_formula(True{}))

# [proof->req~formalcd-metamodel-shape~1]
def Laws.actual_args_total():
  Fixture.indexed_member(Declarations.args_formula(True{}),Declarations.args_valid(True{}),Facts.args_total({==}))

# [proof->req~formalcd-metamodel-shape~1]
def Laws.no_args_set(member):
  Facts.no_args_set({==},Fixture.reflected(Declarations.args_formula(False{}),member))

# [proof->req~formalcd-metamodel-shape~1]
def Laws.shape_valid():
  Shape.valid()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.shape_name_valid():
  Shape.name_valid()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.shape_name_source_law(e):
  Shape.name_source_law(e)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.shape_name_target_law(e):
  Shape.name_target_law(e)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.shape_name_binding_valid():
  Shape.name_binding_valid()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.shape_arity_valid():
  Shape.arity_valid()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.shape_arity_source_law(e):
  Shape.arity_source_law(e)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.shape_arity_target_law(e):
  Shape.arity_target_law(e)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.shape_arity_binding_valid():
  Shape.arity_binding_valid()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.shape_star_has_sing_class():
  Shape.star_has_sing_class()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.vocabulary_signature():
  Meta.signature()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.vocabulary_valid():
  Meta.valid()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.vocabulary_nd_valid():
  Meta.nd_valid()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.vocabulary_ad_valid():
  Meta.ad_valid()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.metadata_naming():
  MetaData.naming()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.metadata_live():
  MetaData.live()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.bindings_classifiers_valid():
  Bindings.classifiers_valid()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.bindings_predefined_valid():
  Bindings.predefined_valid()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.bindings_key_valid():
  Bindings.key_valid()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.declarations_valid(d):
  Declarations.valid(d)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.declarations_indexed(d):
  Declarations.indexed(d)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.declarations_respects(p,b,c,same,mem):
  Declarations.respects(p,b,c,same,mem)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.basic_inclusion(e,h):
  Basic.inclusion(e,h)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.basic_ordinary(e,h):
  Basic.ordinary(e,h)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.basic_defaults():
  Basic.defaults()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.basic_well_formed():
  Basic.well_formed()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.basic_diagram():
  Basic.diagram()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.observation_respects(f,g,same):
  Observation.respects(f,g,same)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_nodes_complete(x):
  Fixture.nodes_complete(x)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_edges_complete(x):
  Fixture.edges_complete(x)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_inventory_complete(x):
  Fixture.inventory_complete(x)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_actual_member(d):
  Fixture.actual_member(d)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_reflected(f,mem):
  Fixture.reflected(f,mem)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_metadata_live():
  Fixture.metadata_live()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_nd_vertex_action(x):
  Fixture.nd_vertex_action(x)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_nd_edge_action(x):
  Fixture.nd_edge_action(x)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_ad_vertex_action(x):
  Fixture.ad_vertex_action(x)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_ad_edge_action(x):
  Fixture.ad_edge_action(x)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_name_distinct(h):
  Fixture.name_distinct(h)

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_same_name():
  Fixture.same_name()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_args_bag():
  Fixture.args_bag()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.fixture_sing_annotation():
  Fixture.sing_annotation()

# [proof->req~formalcd-metamodel-shape~1]
def Laws.observations():
  {==}
