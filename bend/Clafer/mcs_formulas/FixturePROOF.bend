import Base
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Index.bend as Index
import ../../DPGraph/signature/Vocabulary.bend as Builtin
import ../../DPGraph/span/Fixture.bend as Old
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/PositiveFixture.bend as LogicFamily
import ../mcs_family/Rank.bend as Rank
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/WellFormed.bend as WF
import ../mcs_labels/NameFixture.bend as Names
import ../mcs_labels/PositiveFixture.bend as Naming
import ../mcs_labels/SourceFixture.bend as Host
import ../shape/Recipe.bend as Recipe
import ../shape/Slots.bend as Slots
import ../shape_diagram/Declarations.bend as ShapeDeclarations
import ../syntax/Data.bend as Syntax
import ../syntax/Kinds.bend as Kinds
import ./Arguments.bend as Arguments
import ./Bag.bend as Bag
import ./BagFixture.bend as BagFixture
import ./Bank.bend as Admission
import ./BankFixture.bend as BankFixture
import ./Bundle.bend as Bundle
import ./Candidate.bend as Candidate
import ./Code.bend as Bank
import ./Comparison.bend as Comparison
import ./EvaluationFixture.bend as EvaluationFixture
import ./FamilyValidFixture.bend as FamilyValidFixture
import ./Fixture.bend as Fixture
import ./IntegrationFixture.bend as IntegrationFixture
import ./IsolatedFixture.bend as IsolatedFixture
import ./Local.bend as Local
import ./LocalBinding.bend as LocalBinding
import ./MovedFixture.bend as MovedFixture
import ./PermutationFixture.bend as PermutationFixture
import ./PositiveFixture.bend as PositiveFixture
import ./SourceFixture.bend as SourceFixture
import ./WellFormed.bend as WF2
import ./ZeroFixture.bend as ZeroFixture
import ./FixtureLAWS.bend as Laws

# [proof->req~clafer-mcs-formulas~1]
def Laws.candidate_wellformed():
  PositiveFixture.valid()

# [proof->req~clafer-mcs-formulas~1]
def Laws.familyvalidfixture_valid():
  FamilyValidFixture.valid()

# [proof->req~clafer-mcs-formulas~1]
def Laws.integrationfixture_valid():
  IntegrationFixture.valid()

# [proof->req~clafer-mcs-formulas~1]
def Laws.integrationfixture_model():
  IntegrationFixture.model()

# [proof->req~clafer-mcs-formulas~1]
def Laws.integrationfixture_retained_code():
  IntegrationFixture.retained_code()

# [proof->req~clafer-mcs-formulas~1]
def Laws.integrationfixture_local_declared():
  IntegrationFixture.local_declared()

# [proof->req~clafer-mcs-formulas~1]
def Laws.integrationfixture_local_edge():
  IntegrationFixture.local_edge()

# [proof->req~clafer-mcs-formulas~1]
def Laws.integrationfixture_local_source():
  IntegrationFixture.local_source()

# [proof->req~clafer-mcs-formulas~1]
def Laws.integrationfixture_local_target():
  IntegrationFixture.local_target()

# [proof->req~clafer-mcs-formulas~1]
def Laws.sourcefixture_signature():
  SourceFixture.signature()

# [proof->req~clafer-mcs-formulas~1]
def Laws.sourcefixture_endpoints():
  SourceFixture.endpoints()

# [proof->req~clafer-mcs-formulas~1]
def Laws.sourcefixture_binding_valid(repeated,isolated):
  SourceFixture.binding_valid(repeated,isolated)

# [proof->req~clafer-mcs-formulas~1]
def Laws.sourcefixture_formula_valid(repeated,isolated):
  SourceFixture.formula_valid(repeated,isolated)

# [proof->req~clafer-mcs-formulas~1]
def Laws.sourcefixture_arrows_distinct(same):
  SourceFixture.arrows_distinct(same)

# [proof->req~clafer-mcs-formulas~1]
def Laws.bankfixture_live():
  BankFixture.live()

# [proof->req~clafer-mcs-formulas~1]
def Laws.bankfixture_bindings():
  BankFixture.bindings()

# [proof->req~clafer-mcs-formulas~1]
def Laws.bankfixture_admission():
  BankFixture.admission()

# [proof->req~clafer-mcs-formulas~1]
def Laws.bagfixture_box(L,K,E,left,right,proof):
  BagFixture.box(L,K,E,left,right,proof)

# [proof->req~clafer-mcs-formulas~1]
def Laws.movedfixture_live():
  MovedFixture.live()

# [proof->req~clafer-mcs-formulas~1]
def Laws.movedfixture_bindings():
  MovedFixture.bindings()

# [proof->req~clafer-mcs-formulas~1]
def Laws.movedfixture_admission():
  MovedFixture.admission()

# [proof->req~clafer-mcs-formulas~1]
def Laws.movedfixture_same_bag():
  MovedFixture.same_bag()

# [proof->req~clafer-mcs-formulas~1]
def Laws.movedfixture_rejected(key):
  MovedFixture.rejected(key)

# [proof->req~clafer-mcs-formulas~1]
def Laws.candidate_bindings_at(choice):
  Candidate.bindings_at(choice)

# [proof->req~clafer-mcs-formulas~1]
def Laws.candidate_owners_retained(choice):
  Candidate.owners_retained(choice)

# [proof->req~clafer-mcs-formulas~1]
def Laws.candidate_admission_at(choice):
  Candidate.admission_at(choice)

# [proof->req~clafer-mcs-formulas~1]
def Laws.permutationfixture_valid():
  PermutationFixture.valid()

# [proof->req~clafer-mcs-formulas~1]
def Laws.permutationfixture_swapped_valid():
  PermutationFixture.swapped_valid()

# [proof->req~clafer-mcs-formulas~1]
def Laws.permutationfixture_bag():
  PermutationFixture.bag()

# [proof->req~clafer-mcs-formulas~1]
def Laws.permutationfixture_same_bag():
  PermutationFixture.same_bag()

# [proof->req~clafer-mcs-formulas~1]
def Laws.permutationfixture_not_indexed(same):
  PermutationFixture.not_indexed(same)

# [proof->req~clafer-mcs-formulas~1]
def Laws.permutationfixture_admission():
  PermutationFixture.admission()

# [proof->req~clafer-mcs-formulas~1]
def Laws.permutationfixture_rejected(key):
  PermutationFixture.rejected(key)

# [proof->req~clafer-mcs-formulas~1]
def Laws.positivefixture_different_forward(bag):
  PositiveFixture.different_forward(bag)

# [proof->req~clafer-mcs-formulas~1]
def Laws.positivefixture_different_backward(bag):
  PositiveFixture.different_backward(bag)

# [proof->req~clafer-mcs-formulas~1]
def Laws.positivefixture_key(i,j,symbols,bag):
  PositiveFixture.key(i,j,symbols,bag)

# [proof->req~clafer-mcs-formulas~1]
def Laws.positivefixture_total():
  PositiveFixture.total()

# [proof->req~clafer-mcs-formulas~1]
def Laws.positivefixture_valid():
  PositiveFixture.valid()

# [proof->req~clafer-mcs-formulas~1]
def Laws.zerofixture_valid():
  ZeroFixture.valid()

# [proof->req~clafer-mcs-formulas~1]
def Laws.zerofixture_admission():
  ZeroFixture.admission()

# [proof->req~clafer-mcs-formulas~1]
def Laws.zerofixture_no_argument(arg):
  ZeroFixture.no_argument(arg)

# [proof->req~clafer-mcs-formulas~1]
def Laws.zerofixture_literal_key():
  ZeroFixture.literal_key()

# [proof->req~clafer-mcs-formulas~1]
def Laws.zerofixture_rejected(valid):
  ZeroFixture.rejected(valid)

# [proof->req~clafer-mcs-formulas~1]
def Laws.zerofixture_total_rejected(total):
  ZeroFixture.total_rejected(total)

# [proof->req~clafer-mcs-formulas~1]
def Laws.evaluationfixture_occurrences_complete(formula,arg):
  EvaluationFixture.occurrences_complete(formula,arg)

# [proof->req~clafer-mcs-formulas~1]
def Laws.isolatedfixture_respects(first,second,same):
  IsolatedFixture.respects(first,second,same)

# [proof->req~clafer-mcs-formulas~1]
def Laws.isolatedfixture_different(same):
  IsolatedFixture.different(same)

# [proof->req~clafer-mcs-formulas~1]
def Laws.fixture_repeated_images():
  Fixture.repeated_images()

# [proof->req~clafer-mcs-formulas~1]
def Laws.fixture_occurrences_distinct(formula,same):
  Fixture.occurrences_distinct(formula,same)

# [proof->req~clafer-mcs-formulas~1]
def Laws.fixture_permutation_image():
  Fixture.permutation_image()

# [proof->req~clafer-mcs-formulas~1]
def Laws.fixture_declared(id):
  Fixture.declared(id)

# [proof->req~clafer-mcs-formulas~1]
def Laws.fixture_wrong_isolated_not_declared(member):
  Fixture.wrong_isolated_not_declared(member)

# [proof->req~clafer-mcs-formulas~1]
def Laws.observations():
  {==}
