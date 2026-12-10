import Base
import ./LAWS.bend as Laws
import ./Metadata.bend as ImplMetadata
import ./Naming.bend as ImplNaming
import ./DefaultImage.bend as ImplDefaultImage
import ./Defaults.bend as ImplDefaults
import ./Raw.bend as ImplRaw
import ../../DPGraph/ambient/Vertex.bend as Box
import ../../DPGraph/isomorphism/Iso.bend as Relation
import ../../DPGraph/semantic/Diagram.bend as Diagram
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Arity.bend as Arity
import ../../DPGraph/signature/Vocabulary.bend as Symbol
import ../../FormalCD/descent/Defaults.bend as Generic
import ../../FormalCD/descent/Metadata.bend as Descend
import ../../FormalCD/descent/Naming.bend as Naming
import ../../FormalCD/structure/Arrow.bend as Arrow
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../../FormalCD/structure/Raw.bend as Raw
import ../../FormalCD/structure/Supported.bend as Supported
import ../../FormalCD/vocabulary/Builtins.bend as Builtins
import ../../FormalCD/vocabulary/Formula.bend as Formula
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_formulas/Arguments.bend as Arguments
import ../mcs_formulas/Bag.bend as Bag
import ../mcs_formulas/Bank.bend as Admission
import ../mcs_formulas/Bundle.bend as Bundle
import ../mcs_formulas/Code.bend as Bank
import ../mcs_formulas/WellFormed.bend as WF
import ../mcs_gluing/Code.bend as Gluing
import ../mcs_gluing/Declarations.bend as Translation
import ../mcs_gluing/FamilyNamingFixture.bend as FamilyNaming
import ../mcs_gluing/ImageFixture.bend as Images
import ../mcs_gluing/LabelFixture.bend as Labels
import ../mcs_gluing/SourceFixture.bend as Source2
import ../mcs_labels/Code.bend as Labels2
import ../mcs_labels/Fixture.bend as RolesFixture
import ../mcs_labels/NameFixture.bend as Names
import ../mcs_labels/SourceFixture.bend as Source
import ../shape/Slots.bend as Slots
import ./BankFixture.bend as BankFixture
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./ConflictFixture.bend as ConflictFixture
import ./Fixture.bend as Fixture
import ./MetadataFixture.bend as MetadataFixture
import ./NegativeFixture.bend as NegativeFixture
import ./PositiveFixture.bend as PositiveFixture
import ./RichBankFixture.bend as RichBankFixture
import ./SetObserverFixture.bend as SetObserverFixture
import ./UnaryBankFixture.bend as UnaryBankFixture


def Laws.metadata_incidence(C,V,CR,MR,Id,family,roles,labels,annotations,valid):
  ImplMetadata.incidence(C,V,CR,MR,Id,family,roles,labels,annotations,valid)

def Laws.metadata_compatible(C,V,CR,MR,Id,family,roles,labels,annotations,valid):
  ImplMetadata.compatible(C,V,CR,MR,Id,family,roles,labels,annotations,valid)

def Laws.metadata_labeling(C,V,CR,MR,UV,UE,Id,family,roles,labels,annotations,image,inputs,valid):
  ImplMetadata.labeling(C,V,CR,MR,UV,UE,Id,family,roles,labels,annotations,image,inputs,valid)

def Laws.metadata_kind_label(C,V,CR,MR,UV,UE,Id,family,labels,annotations,image,registry,v,same):
  ImplMetadata.kind_label(C,V,CR,MR,UV,UE,Id,family,labels,annotations,image,registry,v,same)

def Laws.naming_descend(C,V,CR,MR,UV,UE,Id,family,labels,annotations,registry,image,inputs,naming):
  ImplNaming.descend(C,V,CR,MR,UV,UE,Id,family,labels,annotations,registry,image,inputs,naming)

def Laws.defaultimage_image_member(S,A,R,V,E,W,F,C,I,bank,map,p,b,c,member,same):
  ImplDefaultImage.image_member(S,A,R,V,E,W,F,C,I,bank,map,p,b,c,member,same)

def Laws.defaultimage_transfer(S,A,R,V,E,W,F,C,I,bank,p,project,source,target,map,edge,h,image_eq,member,project_live,map_live):
  ImplDefaultImage.transfer(S,A,R,V,E,W,F,C,I,bank,p,project,source,target,map,edge,h,image_eq,member,project_live,map_live)

def Laws.defaultimage_inclusion_at(S,A,R,arity,include,V,E,CV,CE,W,F,C,I,Id,vocabulary,source,metadata,vertices,edges,bank,h,selected,source_rule,project_at,target_at,target_live,map_live,given):
  ImplDefaultImage.inclusion_at(S,A,R,arity,include,V,E,CV,CE,W,F,C,I,Id,vocabulary,source,metadata,vertices,edges,bank,h,selected,source_rule,project_at,target_at,target_live,map_live,given)

def Laws.defaultimage_ordinary_at(S,A,R,arity,include,V,E,CV,CE,W,F,C,I,Id,vocabulary,source,metadata,vertices,edges,bank,h,selected,source_rule,project_at,target_at,target_live,map_live,given):
  ImplDefaultImage.ordinary_at(S,A,R,arity,include,V,E,CV,CE,W,F,C,I,Id,vocabulary,source,metadata,vertices,edges,bank,h,selected,source_rule,project_at,target_at,target_live,map_live,given)

def Laws.defaultimage_descend(S,A,R,arity,include,V,E,CV,CE,W,F,C,I,Id,vocabulary,source,metadata,fe,vertices,edges,bank,inputs,defaults):
  ImplDefaultImage.descend(S,A,R,arity,include,V,E,CV,CE,W,F,C,I,Id,vocabulary,source,metadata,fe,vertices,edges,bank,inputs,defaults)

def Laws.defaults_descend(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,inputs,defaults):
  ImplDefaults.descend(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,inputs,defaults)

def Laws.raw_raw(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,target_live):
  ImplRaw.raw(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,target_live)

def Laws.raw_well_formed(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,registry,supported,target_live,compatible,naming_inputs,source_naming,default_inputs,source_defaults):
  ImplRaw.well_formed(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,registry,supported,target_live,compatible,naming_inputs,source_naming,default_inputs,source_defaults)

def Laws.raw_complete(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,registry,supported,target_live,compatible,naming_inputs,source_naming,default_inputs,source_defaults,signature,graph_inputs,admitted):
  ImplRaw.complete(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,registry,supported,target_live,compatible,naming_inputs,source_naming,default_inputs,source_defaults,signature,graph_inputs,admitted)

def Laws.raw_build(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,registry,supported,target_live,compatible,naming_inputs,source_naming,default_inputs,source_defaults,signature,graph_inputs,admitted):
  ImplRaw.build(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,registry,supported,target_live,compatible,naming_inputs,source_naming,default_inputs,source_defaults,signature,graph_inputs,admitted)

def Laws.raw_raw_metadata(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,target_live):
  ImplRaw.raw_metadata(C,V,CR,MR,UV,UE,F,S,A,R,arity,include,Id,family,roles,labels,annotations,image,bank,vocabulary,target_live)



# [proof->req~clafer-gluing-examples~1]
def Laws.candidate_defaults():
  PositiveFixture.raw_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.richbankfixture_admission():
  RichBankFixture.admission()

# [proof->req~clafer-gluing-examples~1]
def Laws.richbankfixture_valid():
  RichBankFixture.valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.richbankfixture_source_defaults():
  RichBankFixture.source_defaults()

# [proof->req~clafer-gluing-examples~1]
def Laws.richbankfixture_inclusion_present():
  RichBankFixture.inclusion_present()

# [proof->req~clafer-gluing-examples~1]
def Laws.richbankfixture_bag_symbol():
  RichBankFixture.bag_symbol()

# [proof->req~clafer-gluing-examples~1]
def Laws.richbankfixture_bag_set_rejected(member):
  RichBankFixture.bag_set_rejected(member)

# [proof->req~clafer-gluing-examples~1]
def Laws.unarybankfixture_valid(V,E,shape,tag,edge,live):
  UnaryBankFixture.valid(V,E,shape,tag,edge,live)

# [proof->req~clafer-gluing-examples~1]
def Laws.unarybankfixture_key(V,E,shape,a,b,i,j,bag):
  UnaryBankFixture.key(V,E,shape,a,b,i,j,bag)

# [proof->req~clafer-gluing-examples~1]
def Laws.metadatafixture_ordinary(e):
  MetadataFixture.ordinary(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.metadatafixture_compatible():
  MetadataFixture.compatible()

# [proof->req~clafer-gluing-examples~1]
def Laws.metadatafixture_source_naming():
  MetadataFixture.source_naming()

# [proof->req~clafer-gluing-examples~1]
def Laws.metadatafixture_preserved():
  MetadataFixture.preserved()

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_admission(complete):
  BankFixture.admission(complete)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_key(complete,i,j,same,bag):
  BankFixture.key(complete,i,j,same,bag)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_valid(complete):
  BankFixture.valid(complete)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_translated_admission(complete):
  BankFixture.translated_admission(complete)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_translated_member(complete,e):
  BankFixture.translated_member(complete,e)

# [proof->req~clafer-gluing-examples~1]
def Laws.bankfixture_hom(complete):
  BankFixture.hom(complete)

# [proof->req~clafer-gluing-examples~1]
def Laws.positivefixture_ordinary_declared(e):
  PositiveFixture.ordinary_declared(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.positivefixture_source_defaults():
  PositiveFixture.source_defaults()

# [proof->req~clafer-gluing-examples~1]
def Laws.positivefixture_target_defaults():
  PositiveFixture.target_defaults()

# [proof->req~clafer-gluing-examples~1]
def Laws.positivefixture_model(complete):
  PositiveFixture.model(complete)

# [proof->req~clafer-gluing-examples~1]
def Laws.positivefixture_diagram():
  PositiveFixture.diagram()

# [proof->req~clafer-gluing-examples~1]
def Laws.positivefixture_raw_valid():
  PositiveFixture.raw_valid()

# [proof->req~clafer-gluing-examples~1]
def Laws.setobserverfixture_respects(V,E,test,f,g,same):
  SetObserverFixture.respects(V,E,test,f,g,same)

# [proof->req~clafer-gluing-examples~1]
def Laws.setobserverfixture_refute(V,E,test,f,g,zero,one,same):
  SetObserverFixture.refute(V,E,test,f,g,zero,one,same)

# [proof->req~clafer-gluing-examples~1]
def Laws.negativefixture_missing_member(member):
  NegativeFixture.missing_member(member)

# [proof->req~clafer-gluing-examples~1]
def Laws.negativefixture_defaults_rejected(defaults):
  NegativeFixture.defaults_rejected(defaults)

# [proof->req~clafer-gluing-examples~1]
def Laws.negativefixture_raw_rejected(valid):
  NegativeFixture.raw_rejected(valid)

# [proof->req~clafer-gluing-examples~1]
def Laws.negativefixture_source_rejected(source):
  NegativeFixture.source_rejected(source)

# [proof->req~clafer-gluing-examples~1]
def Laws.conflictfixture_class_name_rejected(valid):
  ConflictFixture.class_name_rejected(valid)

# [proof->req~clafer-gluing-examples~1]
def Laws.conflictfixture_map_name_rejected(valid):
  ConflictFixture.map_name_rejected(valid)

# [proof->req~clafer-gluing-examples~1]
def Laws.conflictfixture_optional_annotation_rejected(valid):
  ConflictFixture.optional_annotation_rejected(valid)

# [proof->req~clafer-gluing-examples~1]
def Laws.conflictfixture_registry_kinds_distinct(same):
  ConflictFixture.registry_kinds_distinct(same)

# [proof->req~clafer-gluing-examples~1]
def Laws.conflictfixture_predefined_identity_rejected(valid):
  ConflictFixture.predefined_identity_rejected(valid)

# [proof->req~clafer-gluing-examples~1]
def Laws.conflictfixture_mode_incidence():
  ConflictFixture.mode_incidence()

# [proof->req~clafer-gluing-examples~1]
def Laws.conflictfixture_mode_rejected(valid):
  ConflictFixture.mode_rejected(valid)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_original_covered(e):
  Fixture.original_covered(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_used_covered(e):
  Fixture.used_covered(e)

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_original_count():
  Fixture.original_count()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_used_count():
  Fixture.used_count()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_metadata_exact():
  Fixture.metadata_exact()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_root_annotation():
  Fixture.root_annotation()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_user_annotation():
  Fixture.user_annotation()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_root_kind():
  Fixture.root_kind()

# [proof->req~clafer-gluing-examples~1]
def Laws.fixture_metadata_unchanged(complete):
  Fixture.metadata_unchanged(complete)

# [proof->req~clafer-gluing-examples~1]
def Laws.observations():
  {==}
