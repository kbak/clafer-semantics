import Base
import ./LAWS.bend as Laws
import ./Code.bend as ImplCode
import ./Naming.bend as ImplNaming
import ./Facts.bend as ImplFacts
import ./Reserved.bend as ImplReserved
import ./Target.bend as ImplTarget
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../FormalCD/structure/Name.bend as Name
import ../mcs_family/Canonical.bend as Canonical
import ../mcs_family/Family.bend as Family
import ../mcs_family/Occurrence.bend as Occurrence
import ../mcs_family/Roles.bend as Roles
import ../mcs_family/Shared.bend as Shared
import ../shape/Roles.bend as Local
import ../shape/Slots.bend as Slots
import ../shape_diagram/Names.bend as Names
import ../syntax/Data.bend as Syntax
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Expected.bend as Expected
import ./Fixture.bend as Fixture
import ./MovedFixture.bend as Moved
import ./NameFixture.bend as NameFixture
import ./NegativeFixture.bend as NegativeFixture
import ./PositiveFixture.bend as PositiveFixture
import ./SourceFixture.bend as Source


def Laws.code_role_cover(V,E,role):
  ImplCode.role_cover(V,E,role)

def Laws.code_role_disjoint(V,E,v,e,equal):
  ImplCode.role_disjoint(V,E,v,e,equal)

def Laws.code_class_label(V,E,ClassRef,MapRef,code,v,name,observed):
  ImplCode.class_label(V,E,ClassRef,MapRef,code,v,name,observed)

def Laws.code_map_label(V,E,ClassRef,MapRef,code,e,name,observed):
  ImplCode.map_label(V,E,ClassRef,MapRef,code,e,name,observed)

def Laws.code_live(V,E,ClassRef,MapRef,code,classes,maps):
  ImplCode.live(V,E,ClassRef,MapRef,code,classes,maps)

def Laws.naming_ordinary(C,V,CR,MR,family,roles,labels,c,map,proof):
  ImplNaming.ordinary(C,V,CR,MR,family,roles,labels,c,map,proof)

def Laws.naming_ordinary_name(C,V,CR,MR,family,roles,labels,naming,c,map):
  ImplNaming.ordinary_name(C,V,CR,MR,family,roles,labels,naming,c,map)

def Laws.facts_head_name(C,V,CR,MR,family,roles,labels,naming,c):
  ImplFacts.head_name(C,V,CR,MR,family,roles,labels,naming,c)

def Laws.facts_inclusion_name(C,V,CR,MR,family,roles,labels,naming,c,slot):
  ImplFacts.inclusion_name(C,V,CR,MR,family,roles,labels,naming,c,slot)

def Laws.facts_sing_forward(C,V,CR,MR,family,roles,labels,naming,c,given):
  ImplFacts.sing_forward(C,V,CR,MR,family,roles,labels,naming,c,given)

def Laws.facts_sing_backward(C,V,CR,MR,family,roles,labels,naming,c,given):
  ImplFacts.sing_backward(C,V,CR,MR,family,roles,labels,naming,c,given)

def Laws.facts_primitive_forward(C,V,CR,MR,family,roles,labels,naming,c,domain,given):
  ImplFacts.primitive_forward(C,V,CR,MR,family,roles,labels,naming,c,domain,given)

def Laws.facts_primitive_backward(C,V,CR,MR,family,roles,labels,naming,c,domain,given):
  ImplFacts.primitive_backward(C,V,CR,MR,family,roles,labels,naming,c,domain,given)

def Laws.facts_target_name_via_head(C,V,CR,MR,family,roles,labels,naming,c,target,head,target_role,head_role):
  ImplFacts.target_name_via_head(C,V,CR,MR,family,roles,labels,naming,c,target,head,target_role,head_role)

def Laws.reserved_users(C,V,CR,MR,family,roles,labels,naming,c,user):
  ImplReserved.users(C,V,CR,MR,family,roles,labels,naming,c,user)

def Laws.reserved_reserved_names_exclude_users(C,V,CR,MR,family,roles,labels,naming,c,user,reserved):
  ImplReserved.reserved_names_exclude_users(C,V,CR,MR,family,roles,labels,naming,c,user,reserved)

def Laws.target_head_for_target(C,family,c,target,tag):
  ImplTarget.head_for_target(C,family,c,target,tag)

def Laws.target_target_name_via_actual_head(C,V,CR,MR,family,roles,labels,naming,c,target,tag):
  ImplTarget.target_name_via_actual_head(C,V,CR,MR,family,roles,labels,naming,c,target,tag)



# [proof->req~clafer-mcs-disciplines~1]
def Laws.candidate_naming():
  PositiveFixture.valid()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.namefixture_class_live():
  NameFixture.class_live()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.namefixture_map_live():
  NameFixture.map_live()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.namefixture_class_ref_live():
  NameFixture.class_ref_live()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.namefixture_map_ref_live():
  NameFixture.map_ref_live()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.namefixture_role_live():
  NameFixture.role_live()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.namefixture_role_class(owner):
  NameFixture.role_class(owner)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.namefixture_role_map(edge):
  NameFixture.role_map(edge)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.positivefixture_sing_forward(owner,same):
  PositiveFixture.sing_forward(owner,same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.positivefixture_sing_backward(owner,same):
  PositiveFixture.sing_backward(owner,same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.positivefixture_primitive_forward(owner,domain,same):
  PositiveFixture.primitive_forward(owner,domain,same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.positivefixture_primitive_backward(owner,domain,same):
  PositiveFixture.primitive_backward(owner,domain,same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.positivefixture_valid():
  PositiveFixture.valid()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.candidate_class_refs_retained(choice):
  Candidate.class_refs_retained(choice)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.candidate_map_refs_retained(choice):
  Candidate.map_refs_retained(choice)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.candidate_class_names_retained(choice):
  Candidate.class_names_retained(choice)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.negativefixture_moved_rejected(proof):
  NegativeFixture.moved_rejected(proof)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_parent_names():
  Fixture.parent_names()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_dref_names():
  Fixture.dref_names()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_inclusion_names():
  Fixture.inclusion_names()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_class_names():
  Fixture.class_names()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_unicode_target():
  Fixture.unicode_target()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_target_via_head():
  Fixture.target_via_head()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_parents_distinct(same):
  Fixture.parents_distinct(same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_drefs_distinct(same):
  Fixture.drefs_distinct(same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_inclusions_distinct(same):
  Fixture.inclusions_distinct(same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_class_refs_distinct(same):
  Fixture.class_refs_distinct(same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_parent_refs_distinct(same):
  Fixture.parent_refs_distinct(same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_dref_refs_distinct(same):
  Fixture.dref_refs_distinct(same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_inclusion_refs_distinct(same):
  Fixture.inclusion_refs_distinct(same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_role_cover(role):
  Fixture.role_cover(role)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_role_disjoint(same):
  Fixture.role_disjoint(same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_user_reserved_rejected(owner,user,reserved):
  Fixture.user_reserved_rejected(owner,user,reserved)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_graph_valid():
  Fixture.graph_valid()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.observations():
  {==}
