import Base
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Bounds
import ../../FormalCD/structure/Name.bend as Name
import ./BoundaryFixture.bend as BoundaryFixture
import ./CandidateDefault.bend as CandidateDefault
import ./CandidateTraversal.bend as CandidateTraversal
import ./Comparison.bend as Comparison
import ./Context.bend as Context
import ./Data.bend as Syntax
import ./DefaultFixture.bend as DefaultFixture
import ./Defaults.bend as Defaults
import ./Fixture.bend as Fixture
import ./Fold.bend as Fold
import ./Forest.bend as Forest
import ./Kinds.bend as Kinds
import ./Lists.bend as Lists
import ./Resolution.bend as Resolution
import ./SourceFixture.bend as SourceFixture
import ./Traversal.bend as Traversal
import ./FixtureLAWS.bend as Laws

# [proof->req~clafer-finite-traversal~1]
def Laws.candidate_traversal(declaration,children,siblings,parent,depth):
  {==}

# [proof->req~clafer-resolved-syntax~1]
def Laws.candidate_default(group):
  match group:
    case Syntax.Numeric{range}: {==}
    case Syntax.Xor{}: {==}
    case Syntax.Or{}: {==}
    case Syntax.Mux{}: {==}
    case Syntax.Opt{}: {==}

# [proof->req~clafer-resolved-syntax~1]
def Laws.sourcefixture_repeated_names():
  SourceFixture.repeated_names()

# [proof->req~clafer-resolved-syntax~1]
def Laws.sourcefixture_first_identity():
  SourceFixture.first_identity()

# [proof->req~clafer-resolved-syntax~1]
def Laws.sourcefixture_second_identity():
  SourceFixture.second_identity()

# [proof->req~clafer-resolved-syntax~1]
def Laws.sourcefixture_first_reference():
  SourceFixture.first_reference()

# [proof->req~clafer-resolved-syntax~1]
def Laws.sourcefixture_second_reference():
  SourceFixture.second_reference()

# [proof->req~clafer-resolved-syntax~1]
def Laws.sourcefixture_first_super():
  SourceFixture.first_super()

# [proof->req~clafer-constraint-boundary~1]
def Laws.sourcefixture_repeated_constraints():
  SourceFixture.repeated_constraints()

# [proof->req~clafer-constraint-boundary~1]
def Laws.sourcefixture_repeated_scope():
  SourceFixture.repeated_scope()

# [proof->req~clafer-constraint-boundary~1]
def Laws.sourcefixture_repeated_domain():
  SourceFixture.repeated_domain()

# [proof->req~clafer-resolved-syntax~1]
def Laws.sourcefixture_primitive_origin(domain,id):
  SourceFixture.primitive_origin(domain,id)

# [proof->req~clafer-resolved-syntax~1]
def Laws.sourcefixture_primitive_name(domain,id):
  SourceFixture.primitive_name(domain,id)

# [proof->req~clafer-input-wellformedness~1]
def Laws.defaultfixture_first_defaults():
  DefaultFixture.first_defaults()

# [proof->req~clafer-input-wellformedness~1]
def Laws.defaultfixture_second_defaults():
  DefaultFixture.second_defaults()

# [proof->req~clafer-input-wellformedness~1]
def Laws.defaultfixture_override_defaults():
  DefaultFixture.override_defaults()

# [proof->req~clafer-input-wellformedness~1]
def Laws.defaultfixture_inherited_abstract():
  DefaultFixture.inherited_abstract()

# [proof->req~clafer-input-wellformedness~1]
def Laws.defaultfixture_inherited_group():
  DefaultFixture.inherited_group()

# [proof->req~clafer-input-wellformedness~1]
def Laws.defaultfixture_override():
  DefaultFixture.override()

# [proof->req~clafer-input-wellformedness~1]
def Laws.defaultfixture_abstract():
  DefaultFixture.abstract()

# [proof->req~clafer-input-wellformedness~1]
def Laws.defaultfixture_equal_ranges():
  DefaultFixture.equal_ranges()

# [proof->req~clafer-input-wellformedness~1]
def Laws.defaultfixture_opt_child():
  DefaultFixture.opt_child()

# [proof->req~clafer-input-wellformedness~1]
def Laws.defaultfixture_numeric_child():
  DefaultFixture.numeric_child()

# [proof->req~clafer-input-wellformedness~1]
def Laws.defaultfixture_authored_group_override():
  DefaultFixture.authored_group_override()

# [proof->req~clafer-finite-traversal~1]
def Laws.fixture_preorder():
  Fixture.preorder()

# [proof->req~clafer-finite-traversal~1]
def Laws.fixture_third_exact():
  Fixture.third_exact()

# [proof->req~clafer-finite-traversal~1]
def Laws.fixture_fourth_exact():
  Fixture.fourth_exact()

# [proof->req~clafer-finite-traversal~1]
def Laws.fixture_postorder_exact():
  Fixture.postorder_exact()

# [proof->req~clafer-finite-traversal~1]
def Laws.fixture_postorder_meaning():
  Fixture.postorder_meaning()

# [proof->req~clafer-constraint-boundary~1]
def Laws.fixture_repeated_scope_indices():
  Fixture.repeated_scope_indices()

# [proof->req~clafer-constraint-boundary~1]
def Laws.fixture_repeated_domain_indices():
  Fixture.repeated_domain_indices()

# [proof->req~clafer-constraint-boundary~1]
def Laws.boundaryfixture_known_first():
  BoundaryFixture.known_first()

# [proof->req~clafer-constraint-boundary~1]
def Laws.boundaryfixture_known_second():
  BoundaryFixture.known_second()

# [proof->req~clafer-constraint-boundary~1]
def Laws.boundaryfixture_resolved():
  BoundaryFixture.resolved()

# [proof->req~clafer-input-wellformedness~1]
def Laws.boundaryfixture_specialization():
  BoundaryFixture.specialization()

# [proof->req~clafer-resolved-syntax~1]
def Laws.observations():
  {==}
