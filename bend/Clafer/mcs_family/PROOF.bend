import Base
import ./LAWS.bend as Laws
import ./Reference.bend as ImplReference
import ./Family.bend as ImplFamily
import ./Rank.bend as ImplRank
import ./WellFormed.bend as ImplWellFormed
import ./Shared.bend as ImplShared
import ./Occurrence.bend as ImplOccurrence
import ./Roles.bend as ImplRoles
import ./Live.bend as ImplLive
import ./Canonical.bend as ImplCanonical
import ./Inclusions.bend as ImplInclusions
import ./Guards.bend as ImplGuards
import ./Consequences.bend as ImplConsequences
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/semantic/Function.bend as Fn
import ../../DPGraph/semantic/Graph.bend as Graph
import ../../DPGraph/signature/Index.bend as Index
import ../../FormalCD/structure/Metadata.bend as Metadata
import ../../FormalCD/structure/Name.bend as Name
import ../shape/Slots.bend as Slots
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Kinds.bend as Kinds
import ./Candidate.bend as Candidate
import ./Cojoining.bend as Cojoining
import ./Comparison.bend as Comparison
import ./Fixture.bend as Fixture
import ./GuardFixture.bend as GuardFixture
import ./MovedFixture.bend as MovedFixture
import ./PositiveFixture.bend as PositiveFixture
import ./RoleFixture.bend as RoleFixture
import ./SourceFixture.bend as SourceFixture


def Laws.reference_target_iff(C,reference):
  ImplReference.target_iff(C,reference)

def Laws.family_group_observation(C,code,c,actual,same):
  ImplFamily.group_observation(C,code,c,actual,same)

def Laws.rank_no_self(C,next,ranked,c,self):
  ImplRank.no_self(C,next,ranked,c,self)

def Laws.wellformed_no_self_parent(C,family,valid,c,self):
  ImplWellFormed.no_self_parent(C,family,valid,c,self)

def Laws.wellformed_no_self_super(C,family,valid,c,self):
  ImplWellFormed.no_self_super(C,family,valid,c,self)

def Laws.shared_sub_role(P,Q,R,S,slot):
  ImplShared.sub_role(P,Q,R,S,slot)

def Laws.shared_super_role(P,Q,R,S,slot):
  ImplShared.super_role(P,Q,R,S,slot)

def Laws.occurrence_owner_unique(C,family,first,second,same):
  ImplOccurrence.owner_unique(C,family,first,second,same)

def Laws.roles_local_graph_valid(C,family,c):
  ImplRoles.local_graph_valid(C,family,c)

def Laws.roles_binding_at(C,V,family,roles,c,slot):
  ImplRoles.binding_at(C,V,family,roles,c,slot)

def Laws.roles_binding_valid(C,V,family,roles,c,live):
  ImplRoles.binding_valid(C,V,family,roles,c,live)

def Laws.roles_arrow_identity(C,V,family,roles,first,second,same):
  ImplRoles.arrow_identity(C,V,family,roles,first,second,same)

def Laws.live_endpoints(C,V,family,roles,source_rows,source_slots,target_rows,target_slots):
  ImplLive.endpoints(C,V,family,roles,source_rows,source_slots,target_rows,target_slots)

def Laws.canonical_parent(C,family,c,p,parent,slot,source):
  ImplCanonical.parent(C,family,c,p,parent,slot,source)

def Laws.canonical_target(C,family,c,t,target,slot,selected):
  ImplCanonical.target(C,family,c,t,target,slot,selected)

def Laws.canonical_cojoining(C,family):
  ImplCanonical.cojoining(C,family)

def Laws.canonical_live(C,family,rows):
  ImplCanonical.live(C,family,rows)

def Laws.canonical_endpoints(C,family,source_rows,source_slots,target_rows,target_slots):
  ImplCanonical.endpoints(C,family,source_rows,source_slots,target_rows,target_slots)

def Laws.inclusions_no_super(C,family,c,absent,at):
  ImplInclusions.no_super(C,family,c,absent,at)

def Laws.inclusions_head(C,family,c,s,selected):
  ImplInclusions.head(C,family,c,s,selected)

def Laws.inclusions_head_role(C,family,c,s,selected):
  ImplInclusions.head_role(C,family,c,s,selected)

def Laws.inclusions_head_owner(C,family,c,s,selected):
  ImplInclusions.head_owner(C,family,c,s,selected)

def Laws.inclusions_inclusion_mode(C,family,c,at):
  ImplInclusions.inclusion_mode(C,family,c,at)

def Laws.inclusions_ordinary_disjoint(C,family,c,slot,d,included,same):
  ImplInclusions.ordinary_disjoint(C,family,c,slot,d,included,same)

def Laws.inclusions_selected_super(C,family,c,at,rows):
  ImplInclusions.selected_super(C,family,c,at,rows)

def Laws.inclusions_incidence(C,V,family,roles,c,s,selected,at):
  ImplInclusions.incidence(C,V,family,roles,c,s,selected,at)

def Laws.guards_missing_sub_source(C,family,c,s,selected,at,absent,role):
  ImplGuards.missing_sub_source(C,family,c,s,selected,at,absent,role)

def Laws.guards_missing_super_source(C,family,c,s,selected,at,absent,role):
  ImplGuards.missing_super_source(C,family,c,s,selected,at,absent,role)

def Laws.guards_missing_sub_target(C,family,c,s,selected,at,absent,role):
  ImplGuards.missing_sub_target(C,family,c,s,selected,at,absent,role)

def Laws.guards_missing_super_target(C,family,c,s,selected,at,absent,role):
  ImplGuards.missing_super_target(C,family,c,s,selected,at,absent,role)

def Laws.consequences_root_no_maps(C,family,valid,map):
  ImplConsequences.root_no_maps(C,family,valid,map)

def Laws.consequences_root_has_head(C,family):
  ImplConsequences.root_has_head(C,family)

def Laws.consequences_primitive_no_target(C,family,valid,c,d,selected,slot,target):
  ImplConsequences.primitive_no_target(C,family,valid,c,d,selected,slot,target)

def Laws.consequences_primitive_cojoins_root(C,V,family,roles,valid,cojoining,c,d,selected):
  ImplConsequences.primitive_cojoins_root(C,V,family,roles,valid,cojoining,c,d,selected)



# [proof->req~clafer-mcs-disciplines~1]
def Laws.candidate_cojoining():
  ImplCanonical.cojoining(Nat,SourceFixture.family())

# [proof->req~clafer-mcs-disciplines~1]
def Laws.sourcefixture_live():
  SourceFixture.live()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.sourcefixture_cycle():
  SourceFixture.cycle()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.sourcefixture_group_retained(owner):
  SourceFixture.group_retained(owner)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.positivefixture_valid():
  PositiveFixture.valid()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.rolefixture_live():
  RoleFixture.live()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.rolefixture_endpoints():
  RoleFixture.endpoints()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.rolefixture_local_valid(owner):
  RoleFixture.local_valid(owner)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.movedfixture_endpoints():
  MovedFixture.endpoints()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.movedfixture_rejected(proof):
  MovedFixture.rejected(proof)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.guardfixture_head_only(slot):
  GuardFixture.head_only(slot)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.guardfixture_super_head_only(slot):
  GuardFixture.super_head_only(slot)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.guardfixture_cojoining():
  GuardFixture.cojoining()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.guardfixture_endpoints():
  GuardFixture.endpoints()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_cojoining():
  Fixture.cojoining()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_endpoints():
  Fixture.endpoints()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_head_exact(owner):
  Fixture.head_exact(owner)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_head_incidence():
  Fixture.head_incidence()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_source_incidence():
  Fixture.source_incidence()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_target_incidence():
  Fixture.target_incidence()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_no_super(slot):
  Fixture.no_super(slot)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_root_no_maps(slot):
  Fixture.root_no_maps(slot)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_inclusion_mode():
  Fixture.inclusion_mode()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_ordinary_owner():
  Fixture.ordinary_owner()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_inclusion_owner():
  Fixture.inclusion_owner()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_parallel_endpoints():
  Fixture.parallel_endpoints()

# [proof->req~clafer-mcs-disciplines~1]
def Laws.fixture_parallel_distinct(same):
  Fixture.parallel_distinct(same)

# [proof->req~clafer-mcs-disciplines~1]
def Laws.observations():
  {==}
