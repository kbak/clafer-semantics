import Base
import ./LAWS.bend as Laws
import ./Kinds.bend as ImplKinds
import ./Defaults.bend as ImplDefaults
import ./Lists.bend as ImplLists
import ./Resolution.bend as ImplResolution
import ./Forest.bend as ImplForest
import ./Traversal.bend as ImplTraversal
import ./Fold.bend as ImplFold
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
import ./Fixture.bend as Fixture
import ./SourceFixture.bend as SourceFixture


def Laws.kinds_sound(sub,sup,yes):
  ImplKinds.sound(sub,sup,yes)

def Laws.kinds_complete(sub,sup,proof):
  ImplKinds.complete(sub,sup,proof)

def Laws.defaults_apply_correct(d,parent,super):
  ImplDefaults.apply_correct(d,parent,super)

def Laws.defaults_numeric_unrestricted_child():
  ImplDefaults.numeric_unrestricted_child()

def Laws.defaults_opt_child():
  ImplDefaults.opt_child()

def Laws.defaults_opt_range():
  ImplDefaults.opt_range()

def Laws.defaults_numeric_finite_child(lower,upper):
  ImplDefaults.numeric_finite_child(lower,upper)

def Laws.defaults_numeric_positive_child(lower,upper):
  ImplDefaults.numeric_positive_child(lower,upper)

def Laws.defaults_apply_preserves(d,parent,super):
  ImplDefaults.apply_preserves(d,parent,super)

def Laws.defaults_authored_override(A,value,fallback):
  ImplDefaults.authored_override(A,value,fallback)

def Laws.defaults_group_inherited(super):
  ImplDefaults.group_inherited(super)

def Laws.lists_every_member(A,xs,x,member):
  ImplLists.every_member(A,xs,x,member)

def Laws.lists_indexed_member(A,xs,i):
  ImplLists.indexed_member(A,xs,i)

def Laws.lists_get_exact(A,xs,i):
  ImplLists.get_exact(A,xs,i)

def Laws.resolution_referenced_exact(c,i):
  ImplResolution.referenced_exact(c,i)

def Laws.resolution_every_reference(c,id,member):
  ImplResolution.every_reference(c,id,member)

def Laws.resolution_context_known(known,c,resolved):
  ImplResolution.context_known(known,c,resolved)

def Laws.resolution_scope_known(known,c,i,resolved):
  ImplResolution.scope_known(known,c,i,resolved)

def Laws.resolution_binders_unique(known,c,resolved):
  ImplResolution.binders_unique(known,c,resolved)

def Laws.resolution_domain_known(known,c,i,j,resolved):
  ImplResolution.domain_known(known,c,i,j,resolved)

def Laws.forest_list_forest(forest):
  ImplForest.list_forest(forest)

def Laws.forest_forest_list(trees):
  ImplForest.forest_list(trees)

def Laws.forest_child_smaller(declaration,children,tree,child):
  ImplForest.child_smaller(declaration,children,tree,child)

def Laws.forest_branch_child_smaller(declaration,children,tree,member):
  ImplForest.branch_child_smaller(declaration,children,tree,member)

def Laws.traversal_entries_empty(parent,depth):
  ImplTraversal.entries_empty(parent,depth)

def Laws.traversal_entries_branch(d,children,siblings,parent,depth):
  ImplTraversal.entries_branch(d,children,siblings,parent,depth)

def Laws.traversal_entries_cons(tree,siblings,parent,depth):
  ImplTraversal.entries_cons(tree,siblings,parent,depth)

def Laws.traversal_entries_length(forest,parent,depth):
  ImplTraversal.entries_length(forest,parent,depth)

def Laws.traversal_every_entry(ast,entry,member):
  ImplTraversal.every_entry(ast,entry,member)

def Laws.traversal_at_member(ast,i):
  ImplTraversal.at_member(ast,i)

def Laws.traversal_at_exact(ast,i):
  ImplTraversal.at_exact(ast,i)

def Laws.fold_run_correct(A,forest,algebra,supplies):
  ImplFold.run_correct(A,forest,algebra,supplies)

def Laws.fold_empty_equation(A,algebra):
  ImplFold.empty_equation(A,algebra)

def Laws.fold_branch_equation(A,algebra,d,children,siblings,child_supplies,rest_supplies,action):
  ImplFold.branch_equation(A,algebra,d,children,siblings,child_supplies,rest_supplies,action)

def Laws.fold_tree_correct(A,tree,algebra,supplies):
  ImplFold.tree_correct(A,tree,algebra,supplies)

def Laws.fold_tree_equation(A,algebra,d,children,child_supplies,action):
  ImplFold.tree_equation(A,algebra,d,children,child_supplies,action)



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
