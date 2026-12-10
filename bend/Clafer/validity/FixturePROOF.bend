import Base
import ../../DPGraph/multiplicity/Finite.bend as Finite
import ../../DPGraph/navigation/FiniteOrder.bend as Order
import ../../DPGraph/semantic/Fixture.bend as Logic
import ../../DPGraph/signature/Index.bend as Index
import ../../FormalCD/structure/Name.bend as Name
import ../syntax/Context.bend as Context
import ../syntax/Data.bend as Syntax
import ../syntax/Defaults.bend as Defaults
import ../syntax/Kinds.bend as Kinds
import ../syntax/Lists.bend as Lists
import ../syntax/Natural.bend as Natural
import ../syntax/Resolution.bend as Resolution
import ../syntax/Traversal.bend as Traversal
import ./Candidate.bend as Candidate
import ./Comparison.bend as Comparison
import ./Consequences.bend as Consequences
import ./Facts.bend as Facts
import ./Fixture.bend as Fixture
import ./Induction.bend as Induction
import ./InductionFixture.bend as InductionFixture
import ./Negative.bend as Negative
import ./Occurrence.bend as Occurrence
import ./Positions.bend as Positions
import ./Positive.bend as Positive
import ./Project.bend as Project
import ./ProofHelpers.bend as Helper
import ./Rank.bend as Rank
import ./SourceFixture.bend as Source
import ./WellFormed.bend as Input
import ./FixtureLAWS.bend as Laws

# [proof->req~clafer-input-wellformedness~1]
def Laws.candidate_wellformed():
  Positive.sample_valid()

# [proof->req~clafer-input-wellformedness~1]
def Laws.positive_sample_valid():
  Positive.sample_valid()

# [proof->req~clafer-input-wellformedness~1]
def Laws.positions_unique():
  Positions.unique()

# [proof->req~clafer-input-wellformedness~1]
def Laws.positions_recover_index(i):
  Positions.recover_index(i)

# [proof->req~clafer-input-wellformedness~1]
def Laws.positions_select(picked,expected,same):
  Positions.select(picked,expected,same)

# [proof->req~clafer-finite-traversal~1]
def Laws.fixture_occurrence_count(id):
  Fixture.occurrence_count(id)

# [proof->req~clafer-input-wellformedness~1]
def Laws.fixture_repeated_names():
  Fixture.repeated_names()

# [proof->req~clafer-input-wellformedness~1]
def Laws.fixture_distinct_ids(same):
  Fixture.distinct_ids(same)

# [proof->req~clafer-finite-traversal~1]
def Laws.fixture_reference_cycle():
  Fixture.reference_cycle()

# [proof->req~clafer-input-wellformedness~1]
def Laws.negative_duplicate(valid):
  Negative.duplicate(valid)

# [proof->req~clafer-input-wellformedness~1]
def Laws.negative_orphan(valid):
  Negative.orphan(valid)

# [proof->req~clafer-input-wellformedness~1]
def Laws.negative_bad_parents(valid):
  Negative.bad_parents(valid)

# [proof->req~clafer-input-wellformedness~1]
def Laws.negative_bad_kind(valid):
  Negative.bad_kind(valid)

# [proof->req~clafer-input-wellformedness~1]
def Laws.negative_self_super(valid):
  Negative.self_super(valid)

# [proof->req~clafer-input-wellformedness~1]
def Laws.negative_cyclic_super(valid):
  Negative.cyclic_super(valid)

# [proof->req~clafer-input-wellformedness~1]
def Laws.negative_bad_primitive(valid):
  Negative.bad_primitive(valid)

# [proof->req~clafer-input-wellformedness~1]
def Laws.negative_bad_scope(valid):
  Negative.bad_scope(valid)

# [proof->req~clafer-input-wellformedness~1]
def Laws.negative_bad_domain(valid):
  Negative.bad_domain(valid)

# [proof->req~clafer-input-wellformedness~1]
def Laws.negative_candidate_duplicate(valid):
  Negative.candidate_duplicate(valid)

# [proof->req~clafer-finite-traversal~1]
def Laws.inductionfixture_parent_actual_path():
  InductionFixture.parent_actual_path()

# [proof->req~clafer-finite-traversal~1]
def Laws.inductionfixture_super_actual_path():
  InductionFixture.super_actual_path()

# [proof->req~clafer-input-wellformedness~1]
def Laws.observations():
  {==}
