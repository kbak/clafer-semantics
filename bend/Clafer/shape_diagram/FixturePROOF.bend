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
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../shape/Presence.bend as Presence
import ../shape/Realization.bend as Realization
import ../shape/Recipe.bend as Recipe
import ../shape/Roles.bend as Roles
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ./Basic.bend as Basic
import ./BindingFixture.bend as BindingFixture
import ./Bindings.bend as Bindings
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Declarations.bend as Declarations
import ./Fixture.bend as Fixture
import ./Membership.bend as Membership
import ./Metadata.bend as LocalMetadata
import ./NegativeFixture.bend as NegativeFixture
import ./ObservationFixture.bend as ObservationFixture
import ./FixtureLAWS.bend as Laws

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
