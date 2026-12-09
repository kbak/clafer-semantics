import Base
import ./LAWS.bend as Laws
import ./Occurrence.bend as ImplOccurrence
import ./Facts.bend as ImplFacts
import ./Project.bend as ImplProject
import ./Consequences.bend as ImplConsequences
import ./Measures.bend as ImplMeasures
import ./Measure.bend as ImplMeasure
import ./Access.bend as ImplAccess
import ./Induction.bend as ImplInduction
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
import ./Fixture.bend as Fixture
import ./InductionFixture.bend as InductionFixture
import ./Negative.bend as Negative
import ./Positions.bend as Positions
import ./Positive.bend as Positive
import ./ProofHelpers.bend as Helper
import ./Rank.bend as Rank
import ./SourceFixture.bend as Source
import ./WellFormed.bend as Input


def Laws.occurrence_known_member(ast,value,known):
  ImplOccurrence.known_member(ast,value,known)

def Laws.occurrence_known_occurrence(ast,value,known):
  ImplOccurrence.known_occurrence(ast,value,known)

def Laws.facts_matches_sound(referent,id,same):
  ImplFacts.matches_sound(referent,id,same)

def Laws.facts_matches_complete(referent,id,same):
  ImplFacts.matches_complete(referent,id,same)

def Laws.facts_parent_cell(child,parent,proof):
  ImplFacts.parent_cell(child,parent,proof)

def Laws.facts_super_cell(table,child,super,proof):
  ImplFacts.super_cell(table,child,super,proof)

def Laws.facts_parent_lower(ast,d,p,facts,edge):
  ImplFacts.parent_lower(ast,d,p,facts,edge)

def Laws.facts_super_lower(ast,table,d,s,facts,edge):
  ImplFacts.super_lower(ast,table,d,s,facts,edge)

def Laws.project_unique_ids(ast,valid):
  ImplProject.unique_ids(ast,valid)

def Laws.project_root_exists(ast,valid):
  ImplProject.root_exists(ast,valid)

def Laws.project_root_origin(ast,valid):
  ImplProject.root_origin(ast,valid)

def Laws.project_root_shape(ast,valid):
  ImplProject.root_shape(ast,valid)

def Laws.project_parent_exists(ast,valid):
  ImplProject.parent_exists(ast,valid)

def Laws.project_parentless_abstract(ast,valid):
  ImplProject.parentless_abstract(ast,valid)

def Laws.project_nested_abstract(ast,valid):
  ImplProject.nested_abstract(ast,valid)

def Laws.project_primitive_shape(ast,valid):
  ImplProject.primitive_shape(ast,valid)

def Laws.project_unique_domains(ast,valid):
  ImplProject.unique_domains(ast,valid)

def Laws.project_targets_resolved(ast,valid):
  ImplProject.targets_resolved(ast,valid)

def Laws.project_supers_resolved(ast,valid):
  ImplProject.supers_resolved(ast,valid)

def Laws.project_inheritance_kind(ast,valid):
  ImplProject.inheritance_kind(ast,valid)

def Laws.project_inheritance_parent(ast,valid):
  ImplProject.inheritance_parent(ast,valid)

def Laws.project_valid_bounds(ast,valid):
  ImplProject.valid_bounds(ast,valid)

def Laws.project_defaults(ast,valid):
  ImplProject.defaults(ast,valid)

def Laws.project_constraints_resolved(ast,valid):
  ImplProject.constraints_resolved(ast,valid)

def Laws.consequences_parent_lower(ast,valid,d,p,edge):
  ImplConsequences.parent_lower(ast,valid,d,p,edge)

def Laws.consequences_no_self_parent(ast,valid,i):
  ImplConsequences.no_self_parent(ast,valid,i)

def Laws.consequences_no_self_super(ast,valid,i):
  ImplConsequences.no_self_super(ast,valid,i)

def Laws.consequences_rank_witness(ast,valid):
  ImplConsequences.rank_witness(ast,valid)

def Laws.measures_depth_at(entries,i):
  ImplMeasures.depth_at(entries,i)

def Laws.measures_rank_at(table,entries,i):
  ImplMeasures.rank_at(table,entries,i)

def Laws.measure_accessible(n,ranks,x):
  ImplMeasure.accessible(n,ranks,x)

def Laws.access_parent_accessible(ast,facts,x):
  ImplAccess.parent_accessible(ast,facts,x)

def Laws.access_super_accessible(ast,ranked,x):
  ImplAccess.super_accessible(ast,ranked,x)

def Laws.access_parent_wellFounded(ast,valid):
  ImplAccess.parent_wellFounded(ast,valid)

def Laws.access_super_wellFounded(ast,valid):
  ImplAccess.super_wellFounded(ast,valid)

def Laws.access_parent_next(ast,x,y,accessible,edge):
  ImplAccess.parent_next(ast,x,y,accessible,edge)

def Laws.access_super_next(ast,x,y,accessible,edge):
  ImplAccess.super_next(ast,x,y,accessible,edge)

def Laws.induction_parent_bounded(ast,P,facts,bound,x,fits,supplies):
  ImplInduction.parent_bounded(ast,P,facts,bound,x,fits,supplies)

def Laws.induction_parent(ast,P,valid,x,supplies):
  ImplInduction.parent(ast,P,valid,x,supplies)

def Laws.induction_super_bounded(ast,P,ranked,bound,x,fits,supplies):
  ImplInduction.super_bounded(ast,P,ranked,bound,x,fits,supplies)

def Laws.induction_super(ast,P,ranked,x,supplies):
  ImplInduction.super(ast,P,ranked,x,supplies)

def Laws.induction_super_from_valid(ast,P,valid,x):
  ImplInduction.super_from_valid(ast,P,valid,x)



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
