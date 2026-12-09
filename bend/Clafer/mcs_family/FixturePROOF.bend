import Base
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
import ./Canonical.bend as Canonical
import ./Cojoining.bend as Cojoining
import ./Comparison.bend as Comparison
import ./Family.bend as Family
import ./Fixture.bend as Fixture
import ./GuardFixture.bend as GuardFixture
import ./Live.bend as Live
import ./MovedFixture.bend as MovedFixture
import ./Occurrence.bend as Occurrence
import ./PositiveFixture.bend as PositiveFixture
import ./Rank.bend as Rank
import ./Reference.bend as Reference
import ./RoleFixture.bend as RoleFixture
import ./Roles.bend as Roles
import ./Shared.bend as Shared
import ./SourceFixture.bend as SourceFixture
import ./WellFormed.bend as WF
import ./FixtureLAWS.bend as Laws

# [proof->req~clafer-mcs-disciplines~1]
def Laws.candidate_cojoining():
  Canonical.cojoining(Nat,SourceFixture.family())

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
