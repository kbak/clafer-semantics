import Base
import ./LAWS.bend as Laws
import ./Code.bend as ImplCode
import ./Identity.bend as ImplIdentity
import ./Endpoints.bend as ImplEndpoints
import ./Translate.bend as ImplTranslate
import ./Declarations.bend as ImplDeclarations
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/referent/Graph.bend as Used
import ../../DPGraph/referent/Image.bend as Image
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/PositiveFixture.bend as LogicFamily
import ../mcs_family/Rank.bend as Rank
import ../mcs_family/Reference.bend as Reference
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/WellFormed.bend as WF
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../mcs_formulas/Bank.bend as Admission
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_formulas/Code.bend as Bank
import ../mcs_formulas/WellFormed.bend as WF2
import ../mcs_labels/Code.bend as Labels
import ../mcs_labels/Expected.bend as Expected
import ../mcs_labels/Naming.bend as Naming
import ../shape/Roles.bend as Local
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ./BankFixture.bend as BankFixture
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./FamilyNamingFixture.bend as FamilyNamingFixture
import ./Fixture.bend as Fixture
import ./ImageFixture.bend as ImageFixture
import ./LabelFixture.bend as LabelFixture
import ./SourceFixture.bend as SourceFixture
import ./TranslationFixture.bend as TranslationFixture


def Laws.code_label_valid(C,V,CR,MR,UV,UE,family,roles,labels,code,inputs):
  ImplCode.label_valid(C,V,CR,MR,UV,UE,family,roles,labels,code,inputs)

def Laws.code_graph_valid(C,V,CR,MR,UV,UE,family,roles,code,original,source_representatives,target_representatives,source_labels,target_labels):
  ImplCode.graph_valid(C,V,CR,MR,UV,UE,family,roles,code,original,source_representatives,target_representatives,source_labels,target_labels)

def Laws.identity_class_forward(C,V,CR,MR,UV,UE,family,labels,code,valid,x,y,same):
  ImplIdentity.class_forward(C,V,CR,MR,UV,UE,family,labels,code,valid,x,y,same)

def Laws.identity_class_backward(C,V,CR,MR,UV,UE,family,labels,code,valid,x,y,same):
  ImplIdentity.class_backward(C,V,CR,MR,UV,UE,family,labels,code,valid,x,y,same)

def Laws.identity_class_surjective(C,V,CR,MR,UV,UE,family,labels,code,valid):
  ImplIdentity.class_surjective(C,V,CR,MR,UV,UE,family,labels,code,valid)

def Laws.identity_map_forward(C,V,CR,MR,UV,UE,family,labels,code,valid,x,y,same):
  ImplIdentity.map_forward(C,V,CR,MR,UV,UE,family,labels,code,valid,x,y,same)

def Laws.identity_map_backward(C,V,CR,MR,UV,UE,family,labels,code,valid,x,y,same):
  ImplIdentity.map_backward(C,V,CR,MR,UV,UE,family,labels,code,valid,x,y,same)

def Laws.identity_map_surjective(C,V,CR,MR,UV,UE,family,labels,code,valid):
  ImplIdentity.map_surjective(C,V,CR,MR,UV,UE,family,labels,code,valid)

def Laws.endpoints_label(C,V,CR,MR,UV,UE,family,roles,labels,code,inputs,x):
  ImplEndpoints.label(C,V,CR,MR,UV,UE,family,roles,labels,code,inputs,x)

def Laws.endpoints_labeled_forward(C,V,CR,MR,UV,UE,family,roles,labels,code,valid,x,y,same):
  ImplEndpoints.labeled_forward(C,V,CR,MR,UV,UE,family,roles,labels,code,valid,x,y,same)

def Laws.endpoints_labeled_backward(C,V,CR,MR,UV,UE,family,roles,labels,code,valid,x,y,same):
  ImplEndpoints.labeled_backward(C,V,CR,MR,UV,UE,family,roles,labels,code,valid,x,y,same)

def Laws.translate_same(S,A,R,V,E,W,H,first,second,map,equal):
  ImplTranslate.same(S,A,R,V,E,W,H,first,second,map,equal)

def Laws.translate_contains(C,V,E,F,S,A,R,W,H,bank,map,p,binding,member):
  ImplTranslate.contains(C,V,E,F,S,A,R,W,H,bank,map,p,binding,member)

def Laws.translate_observed(C,V,E,F,S,A,R,W,H,bank,map,id,actual,value):
  ImplTranslate.observed(C,V,E,F,S,A,R,W,H,bank,map,id,actual,value)

def Laws.translate_formula_valid(S,A,R,arity,V,E,W,H,source,target,map,signature,valid_map,formula,valid):
  ImplTranslate.formula_valid(S,A,R,arity,V,E,W,H,source,target,map,signature,valid_map,formula,valid)

def Laws.translate_preserves(C,V,E,F,S,A,R,arity,W,H,bank,source,target,map,signature,valid_map,p,binding,declared):
  ImplTranslate.preserves(C,V,E,F,S,A,R,arity,W,H,bank,source,target,map,signature,valid_map,p,binding,declared)

def Laws.translate_hom(C,V,E,F,S,A,R,arity,W,H,bank,source,target,map,signature,valid_map,preservation_map):
  ImplTranslate.hom(C,V,E,F,S,A,R,arity,W,H,bank,source,target,map,signature,valid_map,preservation_map)

def Laws.translate_admission(C,V,E,F,S,A,R,arity,W,H,bank,source,target,map,signature,valid_map,admitted):
  ImplTranslate.admission(C,V,E,F,S,A,R,arity,W,H,bank,source,target,map,signature,valid_map,admitted)

def Laws.translate_of_preimage(C,V,E,F,S,A,R,W,H,bank,map,p,binding,preimage):
  ImplTranslate.of_preimage(C,V,E,F,S,A,R,W,H,bank,map,p,binding,preimage)

def Laws.translate_to_preimage(C,V,E,F,S,A,R,W,H,bank,map,p,binding,original,member):
  ImplTranslate.to_preimage(C,V,E,F,S,A,R,W,H,bank,map,p,binding,original,member)

def Laws.translate_vertices(S,A,R,V,E,W,H,p,binding,map):
  ImplTranslate.vertices(S,A,R,V,E,W,H,p,binding,map)

def Laws.translate_arrows(S,A,R,V,E,W,H,p,binding,map):
  ImplTranslate.arrows(S,A,R,V,E,W,H,p,binding,map)

def Laws.translate_owners(C,V,E,F,S,A,R,W,H,bank,map):
  ImplTranslate.owners(C,V,E,F,S,A,R,W,H,bank,map)

def Laws.declarations_diagram(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original,endpoints):
  ImplDeclarations.diagram(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original,endpoints)

def Laws.declarations_admission(C,V,CR,MR,UV,UE,F,S,A,R,arity,family,roles,labels,code,original,signature,inputs,admitted):
  ImplDeclarations.admission(C,V,CR,MR,UV,UE,F,S,A,R,arity,family,roles,labels,code,original,signature,inputs,admitted)

def Laws.declarations_label_hom(C,V,CR,MR,UV,UE,F,S,A,R,arity,family,roles,labels,code,original,signature,inputs,preservation_inputs):
  ImplDeclarations.label_hom(C,V,CR,MR,UV,UE,F,S,A,R,arity,family,roles,labels,code,original,signature,inputs,preservation_inputs)

def Laws.declarations_declared_image(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original,p,binding,values,member):
  ImplDeclarations.declared_image(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original,p,binding,values,member)

def Laws.declarations_image_declared(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original,p,binding,image):
  ImplDeclarations.image_declared(C,V,CR,MR,UV,UE,F,S,A,R,family,roles,labels,code,original,p,binding,image)



# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_identity():
  Candidate.original_exact()

# [proof->req~clafer-gluing-examples~1]
def Laws.familynamingfixture_family_valid():
  FamilyNamingFixture.family_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.familynamingfixture_naming_valid():
  FamilyNamingFixture.naming_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.sourcefixture_endpoints():
  SourceFixture.endpoints()

# [proof->req~clafer-gluing-examples~1]
def Laws.sourcefixture_normalize(e):
  SourceFixture.normalize(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.labelfixture_source_factor(e):
  LabelFixture.source_factor(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.labelfixture_target_factor(e):
  LabelFixture.target_factor(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.labelfixture_incidence():
  LabelFixture.incidence()

# [proof->req~clafer-gluing-examples~1]
def Laws.labelfixture_parents_distinct(same):
  LabelFixture.parents_distinct(same)

# [proof->req~clafer-gluing-examples~1]
def Laws.labelfixture_parent_names():
  LabelFixture.parent_names()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_classes_valid():
  ImageFixture.classes_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_maps_valid():
  ImageFixture.maps_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_inputs():
  ImageFixture.inputs()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_label_valid():
  ImageFixture.label_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_graph_valid():
  ImageFixture.graph_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_source_at(ref):
  ImageFixture.source_at(ref)

# [proof->req~clafer-gluing-examples~1]
def Laws.imagefixture_target_at(ref):
  ImageFixture.target_at(ref)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_signature():
  BankFixture.signature()

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_binding_valid(e):
  BankFixture.binding_valid(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_formula_valid(e):
  BankFixture.formula_valid(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_admission():
  BankFixture.admission()

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_key(i,j,symbols,bag):
  BankFixture.key(i,j,symbols,bag)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_total():
  BankFixture.total()

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_valid():
  BankFixture.valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_complete(arg):
  BankFixture.complete(arg)

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_valid_at(keep):
  Candidate.valid_at(keep)

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_valid():
  Candidate.valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_original_exact():
  Candidate.original_exact()

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_moved_rejected(same):
  Candidate.moved_rejected(same)

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_original_reflection():
  Candidate.original_reflection()

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_moved_identifies():
  Candidate.moved_identifies()

# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_moved_identity_rejected(reflect):
  Candidate.moved_identity_rejected(reflect)

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_admission():
  TranslationFixture.admission()

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_hom():
  TranslationFixture.hom()

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_declared(id):
  TranslationFixture.declared(id)

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_preimage(id):
  TranslationFixture.preimage(id)

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_head_collision():
  TranslationFixture.head_collision()

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_head_bags():
  TranslationFixture.head_bags()

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_heads_distinct(same):
  TranslationFixture.heads_distinct(same)

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_translated_key_rejected(key):
  TranslationFixture.translated_key_rejected(key)

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_candidate_admission():
  TranslationFixture.candidate_admission()

# [proof->req~clafer-gluing-examples~1]
def Laws.translationfixture_image_member(id):
  TranslationFixture.image_member(id)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_model():
  Fixture.model()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_class_merge():
  Fixture.class_merge()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_classes_distinct(same):
  Fixture.classes_distinct(same)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_head_merge():
  Fixture.head_merge()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_parallel_sources():
  Fixture.parallel_sources()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_parallel_targets():
  Fixture.parallel_targets()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_parallel_distinct(equal):
  Fixture.parallel_distinct(equal)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_source_conflict(incidence):
  Fixture.source_conflict(incidence)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_target_conflict(incidence):
  Fixture.target_conflict(incidence)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_repeated_occurrences(same):
  Fixture.repeated_occurrences(same)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_repeated_images():
  Fixture.repeated_images()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_isolated_retained():
  Fixture.isolated_retained()

# [proof->req~clafer-gluing-examples~1]
def Laws.observations():
  {==}
