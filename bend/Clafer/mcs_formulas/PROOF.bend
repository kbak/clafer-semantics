import Base
import ./LAWS.bend as Laws
import ./Code.bend as ImplCode
import ./Bag.bend as ImplBag
import ./Arguments.bend as ImplArguments
import ./Bank.bend as ImplBank
import ./WellFormed.bend as ImplWellFormed
import ./Bundle.bend as ImplBundle
import ./LocalBinding.bend as ImplLocalBinding
import ./Local.bend as ImplLocal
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
import ./BagFixture.bend as BagFixture
import ./BankFixture.bend as BankFixture
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./EvaluationFixture.bend as EvaluationFixture
import ./FamilyValidFixture.bend as FamilyValidFixture
import ./Fixture.bend as Fixture
import ./IntegrationFixture.bend as IntegrationFixture
import ./IsolatedFixture.bend as IsolatedFixture
import ./MovedFixture.bend as MovedFixture
import ./PermutationFixture.bend as PermutationFixture
import ./PositiveFixture.bend as PositiveFixture
import ./SourceFixture.bend as SourceFixture
import ./ZeroFixture.bend as ZeroFixture


def Laws.code_contains(C,V,E,F,S,A,R,code,id,f,observed):
  ImplCode.contains(C,V,E,F,S,A,R,code,id,f,observed)

def Laws.code_respects(C,V,E,F,S,A,R,code,p,first,second,same,member):
  ImplCode.respects(C,V,E,F,S,A,R,code,p,first,second,same,member)

def Laws.code_diagram(C,V,E,F,S,A,R,shape,code,endpoints):
  ImplCode.diagram(C,V,E,F,S,A,R,shape,code,endpoints)

def Laws.bag_same_targets(L,E,left,right,same):
  ImplBag.same_targets(L,E,left,right,same)

def Laws.bag_refl(L,E,target):
  ImplBag.refl(L,E,target)

def Laws.bag_symm(L,K,E,left,right,same):
  ImplBag.symm(L,K,E,left,right,same)

def Laws.arguments_refl(S,A,R,V,E,formula):
  ImplArguments.refl(S,A,R,V,E,formula)

def Laws.arguments_of_formula_same(S,A,R,V,E,f,g,same):
  ImplArguments.of_formula_same(S,A,R,V,E,f,g,same)

def Laws.arguments_realizes(S,A,R,arity,V,E,shape,formula,valid):
  ImplArguments.realizes(S,A,R,arity,V,E,shape,formula,valid)

def Laws.bank_bindings(C,V,E,F,S,A,R,arity,shape,code,admitted):
  ImplBank.bindings(C,V,E,F,S,A,R,arity,shape,code,admitted)

def Laws.bank_live(C,V,E,F,S,A,R,arity,shape,code,admitted):
  ImplBank.live(C,V,E,F,S,A,R,arity,shape,code,admitted)

def Laws.bank_admit(C,V,E,F,S,A,R,arity,shape,code,values,valid):
  ImplBank.admit(C,V,E,F,S,A,R,arity,shape,code,values,valid)

def Laws.bank_declared_at(C,V,E,F,S,A,R,arity,shape,code,id,observed):
  ImplBank.declared_at(C,V,E,F,S,A,R,arity,shape,code,id,observed)

def Laws.wellformed_no_zero_arrow(C,V,E,F,S,A,R,code,valid,id,empty):
  ImplWellFormed.no_zero_arrow(C,V,E,F,S,A,R,code,valid,id,empty)

def Laws.wellformed_formula_injective(C,V,E,F,S,A,R,code,key,i,j,f,g,first,second,same):
  ImplWellFormed.formula_injective(C,V,E,F,S,A,R,code,key,i,j,f,g,first,second,same)

def Laws.wellformed_well_formed_injective(C,V,E,F,S,A,R,code,valid,i,j,f,g,first,second,same):
  ImplWellFormed.well_formed_injective(C,V,E,F,S,A,R,code,valid,i,j,f,g,first,second,same)

def Laws.bundle_family_valid(C,V,F,CR,MR,S,A,R,family,roles,labels,formulas,valid):
  ImplBundle.family_valid(C,V,F,CR,MR,S,A,R,family,roles,labels,formulas,valid)

def Laws.bundle_cojoining(C,V,F,CR,MR,S,A,R,family,roles,labels,formulas,valid):
  ImplBundle.cojoining(C,V,F,CR,MR,S,A,R,family,roles,labels,formulas,valid)

def Laws.bundle_naming(C,V,F,CR,MR,S,A,R,family,roles,labels,formulas,valid):
  ImplBundle.naming(C,V,F,CR,MR,S,A,R,family,roles,labels,formulas,valid)

def Laws.bundle_formulas_valid(C,V,F,CR,MR,S,A,R,family,roles,labels,formulas,valid):
  ImplBundle.formulas_valid(C,V,F,CR,MR,S,A,R,family,roles,labels,formulas,valid)

def Laws.bundle_diagram(C,V,F,CR,MR,S,A,R,code,endpoints):
  ImplBundle.diagram(C,V,F,CR,MR,S,A,R,code,endpoints)

def Laws.bundle_model_diagram(C,V,F,CR,MR,S,A,R,arity,model):
  ImplBundle.model_diagram(C,V,F,CR,MR,S,A,R,arity,model)

def Laws.bundle_model_valid(C,V,F,CR,MR,S,A,R,arity,model):
  ImplBundle.model_valid(C,V,F,CR,MR,S,A,R,arity,model)

def Laws.localbinding_row_at(C,family,c,row,observed):
  ImplLocalBinding.row_at(C,family,c,row,observed)

def Laws.localbinding_local_valid(C,family,c,row,same):
  ImplLocalBinding.local_valid(C,family,c,row,same)

def Laws.localbinding_valid(C,V,family,roles,c,row,same,live):
  ImplLocalBinding.valid(C,V,family,roles,c,row,same,live)

def Laws.local_contains(C,V,family,roles,c,row,same,original,member):
  ImplLocal.contains(C,V,family,roles,c,row,same,original,member)

def Laws.local_respects(C,V,family,roles,c,row,same,p,first,second,equal,member):
  ImplLocal.respects(C,V,family,roles,c,row,same,p,first,second,equal,member)

def Laws.local_diagram(C,V,family,roles,c,row,same,endpoints):
  ImplLocal.diagram(C,V,family,roles,c,row,same,endpoints)

def Laws.local_translate_valid(C,V,family,roles,c,row,same,original,valid,live):
  ImplLocal.translate_valid(C,V,family,roles,c,row,same,original,valid,live)

def Laws.local_local_declared(C,V,family,roles,c,row,same,original,valid,member,live):
  ImplLocal.local_declared(C,V,family,roles,c,row,same,original,valid,member,live)

def Laws.local_indexed(C,V,family,roles,c,row,same,item,live):
  ImplLocal.indexed(C,V,family,roles,c,row,same,item,live)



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
