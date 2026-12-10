import Base
import ./LAWS.bend as Laws
import ./Names.bend as ImplNames
import ./Bindings.bend as ImplBindings
import ./Declarations.bend as ImplDeclarations
import ./Metadata.bend as ImplMetadata
import ./Basic.bend as ImplBasic
import ./Membership.bend as ImplMembership
import ./Facts.bend as ImplFacts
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
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../shape/Presence.bend as Presence
import ../shape/Realization.bend as Realization
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ./BindingFixture.bend as BindingFixture
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./NegativeFixture.bend as NegativeFixture
import ./ObservationFixture.bend as ObservationFixture


def Laws.names_valid_append(first,second,first_valid,second_valid):
  ImplNames.valid_append(first,second,first_valid,second_valid)

def Laws.names_append_text(first,second):
  ImplNames.append_text(first,second)

def Laws.names_target_text(name):
  ImplNames.target_text(name)

def Laws.names_append_same(first,first2,second,second2,left,right):
  ImplNames.append_same(first,first2,second,second2,left,right)

def Laws.bindings_inverse_valid(recipe,parent):
  ImplBindings.inverse_valid(recipe,parent)

def Laws.bindings_triangle_valid(recipe,parent,reference):
  ImplBindings.triangle_valid(recipe,parent,reference)

def Laws.bindings_key_valid(recipe,parent,reference):
  ImplBindings.key_valid(recipe,parent,reference)

def Laws.declarations_valid(recipe,d):
  ImplDeclarations.valid(recipe,d)

def Laws.declarations_indexed(recipe,d):
  ImplDeclarations.indexed(recipe,d)

def Laws.declarations_respects(recipe,p,b,c,same,mem):
  ImplDeclarations.respects(recipe,p,b,c,same,mem)

def Laws.metadata_no_inclusion(recipe,edge,equal):
  ImplMetadata.no_inclusion(recipe,edge,equal)

def Laws.metadata_naming(recipe):
  ImplMetadata.naming(recipe)

def Laws.metadata_live(recipe):
  ImplMetadata.live(recipe)

def Laws.metadata_target_name(recipe,parent,reference):
  ImplMetadata.target_name(recipe,parent,reference)

def Laws.basic_ordinary(recipe,edge,proof):
  ImplBasic.ordinary(recipe,edge,proof)

def Laws.basic_well_formed(recipe):
  ImplBasic.well_formed(recipe)

def Laws.basic_diagram(recipe):
  ImplBasic.diagram(recipe)

def Laws.basic_realization(recipe):
  ImplBasic.realization(recipe)

def Laws.basic_supported_realization(recipe):
  ImplBasic.supported_realization(recipe)

def Laws.membership_key_binding(recipe,formula,member,selected):
  ImplMembership.key_binding(recipe,formula,member,selected)

def Laws.membership_inverse_binding(recipe,formula,member,selected):
  ImplMembership.inverse_binding(recipe,formula,member,selected)

def Laws.membership_key_conditions(recipe,formula,member,selected):
  ImplMembership.key_conditions(recipe,formula,member,selected)

def Laws.membership_inverse_conditions(recipe,formula,member,selected):
  ImplMembership.inverse_conditions(recipe,formula,member,selected)

def Laws.membership_inverse_declared(recipe,parent):
  ImplMembership.inverse_declared(recipe,parent)

def Laws.membership_key_declared(recipe,set,parent):
  ImplMembership.key_declared(recipe,set,parent)

def Laws.facts_inverse_left(recipe,parent):
  ImplFacts.inverse_left(recipe,parent)

def Laws.facts_inverse_right(recipe,parent):
  ImplFacts.inverse_right(recipe,parent)

def Laws.facts_inverse_head(recipe,parent):
  ImplFacts.inverse_head(recipe,parent)

def Laws.facts_inverse_parent(recipe,parent):
  ImplFacts.inverse_parent(recipe,parent)

def Laws.facts_triangle_first(recipe,parent,reference):
  ImplFacts.triangle_first(recipe,parent,reference)

def Laws.facts_triangle_middle(recipe,parent,reference):
  ImplFacts.triangle_middle(recipe,parent,reference)

def Laws.facts_triangle_last(recipe,parent,reference):
  ImplFacts.triangle_last(recipe,parent,reference)

def Laws.facts_triangle_head(recipe,parent,reference):
  ImplFacts.triangle_head(recipe,parent,reference)

def Laws.facts_triangle_deref(recipe,parent,reference):
  ImplFacts.triangle_deref(recipe,parent,reference)

def Laws.facts_triangle_target(recipe,parent,reference):
  ImplFacts.triangle_target(recipe,parent,reference)

def Laws.facts_key_center(recipe,parent,reference):
  ImplFacts.key_center(recipe,parent,reference)

def Laws.facts_key_source(recipe,parent,reference):
  ImplFacts.key_source(recipe,parent,reference)

def Laws.facts_key_target(recipe,parent,reference):
  ImplFacts.key_target(recipe,parent,reference)

def Laws.facts_key_parent(recipe,parent,reference):
  ImplFacts.key_parent(recipe,parent,reference)

def Laws.facts_key_deref(recipe,parent,reference):
  ImplFacts.key_deref(recipe,parent,reference)

def Laws.facts_head_name(recipe):
  ImplFacts.head_name(recipe)

def Laws.facts_source_name(recipe,parent):
  ImplFacts.source_name(recipe,parent)

def Laws.facts_target_name(recipe,reference):
  ImplFacts.target_name(recipe,reference)

def Laws.facts_head_map_name(recipe,parent):
  ImplFacts.head_map_name(recipe,parent)

def Laws.facts_parent_map_name(recipe,parent):
  ImplFacts.parent_map_name(recipe,parent)

def Laws.facts_deref_map_name(recipe,reference):
  ImplFacts.deref_map_name(recipe,reference)



# [proof->req~clafer-individual-shapes~1]
def Laws.candidate_declared():
  Fixture.key_declared()

# [proof->req~clafer-individual-shapes~1]
def Laws.bindingfixture_swapped_valid():
  BindingFixture.swapped_valid()

# [proof->req~clafer-individual-shapes~1]
def Laws.bindingfixture_key_valid(flag):
  BindingFixture.key_valid(flag)

# [proof->req~clafer-individual-shapes~1]
def Laws.bindingfixture_image_exact(flag,i):
  BindingFixture.image_exact(flag,i)

# [proof->req~clafer-individual-shapes~1]
def Laws.bindingfixture_swapped_not_same(same):
  BindingFixture.swapped_not_same(same)

# [proof->req~clafer-individual-shapes~1]
def Laws.bindingfixture_root_key_valid():
  BindingFixture.root_key_valid()

# [proof->req~clafer-individual-shapes~1]
def Laws.negativefixture_swapped_rejected(member):
  NegativeFixture.swapped_rejected(member)

# [proof->req~clafer-individual-shapes~1]
def Laws.negativefixture_bag_target_not_set(member):
  NegativeFixture.bag_target_not_set(member)

# [proof->req~clafer-individual-shapes~1]
def Laws.negativefixture_bag_no_key(formula,member,selected):
  NegativeFixture.bag_no_key(formula,member,selected)

# [proof->req~clafer-individual-shapes~1]
def Laws.negativefixture_root_set_no_key(formula,member,selected):
  NegativeFixture.root_set_no_key(formula,member,selected)

# [proof->req~clafer-individual-shapes~1]
def Laws.negativefixture_empty_root_bank(formula,member):
  NegativeFixture.empty_root_bank(formula,member)

# [proof->req~clafer-individual-shapes~1]
def Laws.observationfixture_set_target_respects(recipe,f,g,same):
  ObservationFixture.set_target_respects(recipe,f,g,same)

# [proof->req~clafer-individual-shapes~1]
def Laws.observationfixture_key_deref_respects(recipe,f,g,same):
  ObservationFixture.key_deref_respects(recipe,f,g,same)

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_declared(recipe,item):
  Fixture.declared(recipe,item)

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_diagram(kind,parent):
  Fixture.diagram(kind,parent)

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_identity(kind,parent):
  Fixture.identity(kind,parent)

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_key_declared():
  Fixture.key_declared()

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_invalid_interval_diagram():
  Fixture.invalid_interval_diagram()

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_empty_name_diagram():
  Fixture.empty_name_diagram()

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_unicode_name_exact():
  Fixture.unicode_name_exact()

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_empty_name_exact():
  Fixture.empty_name_exact()

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_inverse_image_exact():
  Fixture.inverse_image_exact()

# [proof->req~clafer-individual-shapes~1]
def Laws.fixture_triangle_image_exact():
  Fixture.triangle_image_exact()

# [proof->req~clafer-individual-shapes~1]
def Laws.observations():
  {==}
